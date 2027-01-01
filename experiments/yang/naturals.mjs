import fs from 'node:fs'
const root=process.argv[2]||'.'
const save=process.argv[3]
const p=Number(process.argv[4]||21),S=10n**BigInt(p)
const f=n=>JSON.parse(fs.readFileSync(root+'/'+(n==='s'?'sum-400':'energy-400')+'.json','utf8'))
const x=f('s'),d=BigInt(x.dimension),N=BigInt(x.length)
const primal=x.entries.map(z=>BigInt(z)/10n**BigInt(x.places-p))
let A=0n,U=0n
for(const [i,t] of primal.entries()){
 if((i===0?t!==S:t<primal[i-1])||d*BigInt(i)*t*t+(d+4n)*U>(2n*d+4n)*A*t)throw Error('entry '+i)
 A+=t;U+=t*t
}
function dual(k){
 const y=f(k)
 const e=y.weights.map(z=>BigInt(z)/10n**BigInt(y.places-p)).reverse()
 let C=k==='e'?(2n*d+4n)*S:d*S,D=k==='e'?2n*N*d*S:0n
 const c=C,r=D
 let i=N-1n
 for(const t of e){
   const w=d*i*t+D-C
   if(w<=0n)throw Error('weight '+i)
   C+=(C+(d+2n)*t)**2n/w+1n;D+=(d+4n)*t;i--
 }
 if(i!==0n)throw Error('length')
 return {e,c,r,H:C-D}
}
const format=v=>'[\n'+v.join(',\n')+']'
const s=dual('s'),b=dual('e')
console.log(String(S),String(N),String(d),String(A),String(s.H),String(b.H))
let text=`def scale : ℕ := ${S}
def total : ℕ := ${A}
def maxTotalSq : ℕ := ${s.H}
def maxEnergy : ℕ := ${b.H}

def entries : List ℕ := ${format(primal.slice(1))}

def sumWeights : List ℕ := ${format(s.e)}

def energyWeights : List ℕ := ${format(b.e)}

theorem entries_ok : primal 5 total 1 scale scale (scale*scale) entries = true := by
  decide +kernel

theorem upper_ok : dual 5 maxTotalSq 399 (5*scale) 0 sumWeights = true := by
  decide +kernel

theorem energy_ok : dual 5 maxEnergy 399 (14*scale) (4000*scale) energyWeights = true := by
  decide +kernel
`
if(save)fs.writeFileSync(save,text)
