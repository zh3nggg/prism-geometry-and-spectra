// Certificate checker. The solver is neither imported nor trusted.
import fs from 'node:fs'
import assert from 'node:assert/strict'
const positive=x=>{assert(x>0n);return x}
const read=x=>{assert(typeof x==='string' && /^(?:[1-9][0-9]*|0)$/.test(x));return BigInt(x)}
const ceil=(x,y)=>(x+y-1n)/positive(y)
function verify(path,kind,d,n){
  const z=JSON.parse(fs.readFileSync(path,'utf8'))
  assert.equal(z.kind,kind)
  assert.equal(z.dimension,Number(d));assert.equal(z.length,Number(n))
  assert.equal(z.entries.length,Number(n));assert.equal(z.weights.length,Number(n-1n))
  assert(Number.isSafeInteger(z.places) && z.places>=0 && z.places<=200)
  const S=10n**BigInt(z.places),a=z.entries.map(read),y=z.weights.map(read)
  assert.equal(a[0],S)
  let A=S,U=S*S
  for(let i=1;i<a.length;i++){
    const x=a[i]
    assert(x>=a[i-1])
    assert(d*BigInt(i)*x*x+(d+4n)*U<=(2n*d+4n)*A*x)
    A+=x;U+=x*x
  }
  let C=kind==='sum'?S:ceil((2n*d+4n)*S,d),D=kind==='sum'?0n:2n*n*S
  for(let i=a.length-1;i>=1;i--){
    const r=y[i-1],w=BigInt(i)*r+D-C
    C+=ceil((d*C+(d+2n)*r)**2n,d*d*positive(w))
    D+=(d+4n)*r/d
  }
  const H=positive(C-D),P=kind==='sum'?d*A*A:(2n*d+4n)*A*A-2n*n*d*U
  assert(0n<P && P<=H*S*d)
  return {S,A,H,P}
}
const places=18n,F=10n**places
function decimal(x){
  const s=x.toString().padStart(Number(places)+1,'0')
  return s.slice(0,-Number(places))+'.'+s.slice(-Number(places))
}
function root(x,y,k,up=false) {
  const N=positive(x)*F**k/positive(y)
  let a=0n,b=F
  while(b**k<=N)b*=2n
  while(a+1n<b){
    const t=(a+b)/2n
    if(t**k>N)b=t
    else a=t
  }
  return up?b:a
}
function main([dd,nn,sum,en]){
  const d=read(dd),n=read(nn)
  assert(4n<=d&&d<=500n&&n>=1n&&n<10000000n)
  const u=verify(sum,'sum',d,n),v=verify(en,'energy',d,n)
  const gap=o=>decimal(ceil((o.H*o.S*d-o.P)*F,o.P))
  // Finite length bounds, directly in terms of the prefix sum.
  const lower=root(((d+2n)*u.A*2n*n*n)**d,(u.S*d*n*(2n*n*n+1n))**d*n**2n,d)
  const sumUpper=root(((d+2n)*(n*n+1n))**(2n*d)*u.H**d,(d*n**3n)**(2n*d)*n**4n*u.S**d,2n*d,true)
  // K^2 <= gamma beta / c * H/S / (n (n^2-1/4)^((1+4/d)/2))
  const energyUpper=root(((d+2n)*(d+4n)*v.H)**(2n*d)*4n**(d+4n),
    (4n*d*n*v.S)**(2n*d)*(4n*n*n-1n)**(d+4n),4n*d,true)
  const upper=sumUpper<energyUpper?sumUpper:energyUpper
  assert(lower<upper)
  console.log([dd,nn,decimal(u.A*F/u.S),decimal(root(u.H,u.S,2n,true)),gap(u),gap(v),
    decimal(lower),decimal(sumUpper),decimal(energyUpper),decimal(ceil((upper-lower)*F,lower))].join(' '))
}
main(process.argv.slice(2))
