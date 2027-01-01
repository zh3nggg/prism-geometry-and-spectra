// Candidate generator only. The independent integer checker does not use this code.
import fs from 'node:fs'
import { performance } from 'node:perf_hooks'
const [dText='5',nText='400',kind='sum',out,prec='60',logT='13'] = process.argv.slice(2)
const d=BigInt(dText), N=Number(nText), n=BigInt(N), S=10n**BigInt(prec)
if (d<4n || !Number.isSafeInteger(N) || N<2 || !['sum','energy'].includes(kind)) throw Error('parameters')
const b=2n*S+4n*S/d, gamma=S+4n*S/d
const mul=(x,y)=>x*y/S, div=(x,y)=>x*S/y, float=x=>Number(x)/Number(S)
const started=performance.now()

// Use exact common-denominator inputs for feasibility and Armijo tests.
function assemble(a) {
  let A=S,U=S*S
  const gap=[0n], diag=[0n]
  for(let i=1;i<N;i++){
    const x=a[i], t=BigInt(i)
    const value=(2n*d+4n)*A*x-(d+4n)*U-d*t*x*x
    if(value<=0n)return null
    gap[i]=value
    diag[i]=2n*t*x-(2n*d+4n)*A/d
    A+=x; U+=x*x
  }
  const objective=kind==='sum'?d*A*A:(2n*d+4n)*A*A-2n*n*d*U
  return objective<=0n?null:{a,A,U,diag,gap,objective}
}
// Eliminate coordinates backwards. The forward state consists of the
// running sum of steps, and the sum of steps times the current entries.
function newton({a,A,gap,diag,objective},T) {
  let m00,m01,m11,l0,l1,L
  if(kind==='sum'){
    l0=-div(2n*T*S,A); l1=0n; L=0n
    m00=div(-l0,A); m01=0n; m11=0n
  }else{
    const R=d*S*S*S/objective, k=T*R, r0=mul(2n*b,A), r1=-4n*n*S
    l0=-mul(k,r0); l1=-mul(k,r1); L=4n*n*k
    m00=-mul(l0,mul(R,r0))-mul(k,2n*b)
    m01=-mul(l0,mul(R,r1)); m11=-mul(l1,mul(R,r1))
  }
  const policy=[]
  let descent=0n
  for(let i=N-1;i>0;i--){
    const x=a[i], r=d*S*S*S/gap[i], y=-mul(mul(b,x),r), z=mul(2n*gamma,r), u=mul(diag[i],r)
    const v0=m00+mul(m01,x), v1=m01+mul(m11,x)
    const B0=v0-mul(b,r)+mul(u,y), B1=v1+mul(u,z)
    const C=v0+mul(v1,x)+L+2n*BigInt(i)*r+mul(u,u)
    const h=l0+mul(l1,x)+u
    if(C<=0n) throw Error('Hessian '+i)
    policy[i]=[B0,B1,C,h]
    descent+=h*h/C
    m00+=mul(y,y)-B0*B0/C
    m01+=mul(y,z)-B0*B1/C
    m11+=mul(z,z)-B1*B1/C
    l0+=y-B0*h/C; l1+=z-B1*h/C
    L+=mul(2n*gamma,r)
  }
  let p=0n,q=0n
  const delta=[0n]
  for(let i=1;i<N;i++){
    const [B0,B1,C,h]=policy[i]
    const step=-(B0*p+B1*q+h*S)/C
    delta[i]=step; p+=step; q+=mul(a[i],step)
  }
  return {delta,descent:float(descent)}
}

const logratio=(x,y)=>Math.log1p(Number(x-y)/Number(y))
function search(s,T,delta,descent){
  for(let den=1n;den<2n**75n;den*=2n){
    const t=assemble(s.a.map((x,i)=>x+delta[i]/den))
    if(!t)continue
    let change=Number(T)*logratio(t.objective,s.objective)
    for(let i=1;i<N;i++)change+=logratio(t.gap[i],s.gap[i])
    if(change>=0.02*descent/Number(den))return t
  }
  throw Error('line search failed')
}
let A=S
const a=[S]
for(let i=1;i<N;i++){
  a[i]=(d+2n)*A/(d*BigInt(i))
  A+=a[i]
}
let state=assemble(a), T=1n, steps=0
for(let j=0;j<=Number(logT);j++,T*=10n){
  for(let k=0;k<85;k++){
    const {delta,descent}=newton(state,T)
    if(descent<1e-20)break
    if(k===84) throw Error('iterations '+j+' '+descent)
    state=search(state,T,delta,descent)
    steps++
  }
}
T/=10n
const y=state.gap.slice(1).map(g=>state.objective*S/(T*g))
const sorted=[...state.a].sort((a,b)=>a<b?-1:a>b?1:0)
if(!assemble(sorted)||sorted[0]!==S)throw Error('primal')
const z={dimension:Number(d),length:N,places:Number(prec),kind,entries:sorted.map(String),weights:y.map(String)}
if(out)fs.writeFileSync(out,JSON.stringify(z)+'\n')
console.log(dText,nText,kind,steps,Math.round(performance.now()-started)+'ms',float(state.A),float(state.objective/(S*d)),float(y[0]),float(y.at(-1)))
