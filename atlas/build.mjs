// From the repository root, run node atlas/build.mjs. No network or Lean build.
import { readFileSync, existsSync, readdirSync, writeFileSync, mkdirSync } from 'node:fs'
import { execFileSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { resolve } from 'node:path'
import { createHash } from 'node:crypto'
import { Script } from 'node:vm'
import assert from 'node:assert/strict'
import { attach } from './unlisted.mjs'
import { research } from './topics.mjs'
import { preview } from './preview.mjs'

const root=process.cwd(), here=fileURLToPath(new URL('.',import.meta.url))
const input=f=>readFileSync(f,'utf8').replace(/\r\n/g,'\n')
const asset=f=>input(resolve(here,f)).trim()
const git=(...args)=>execFileSync('git',args,{encoding:'utf8'}).trim()
const config=JSON.parse(asset('project.json'))
const {name,slug,namespace,firstFile,start,field}=config
assert(/^[A-Z]+$/.test(name)&&/^[a-z-]+$/.test(slug))
assert(!namespace||/^[A-Z][A-Za-z]+$/.test(namespace))
const repo='https://github.com/zh3nggg/'+slug
const formal=!!namespace
assert.equal(formal,!!firstFile)
const draft=process.argv.includes('--preview')
const dest=draft?resolve(here,'preview'):resolve(root,'docs')
// Navigation-only edits leave the linked research revision unchanged.
const researchPaths=['lean','projects',':(exclude)projects/README.md',':(exclude)projects/*/guide.md']
if(!draft){
  assert.equal(git('diff','HEAD','--name-only','--',...researchPaths),'', 'Commit the research sources first')
  assert.equal(git('ls-files','--others','--exclude-standard','--',...researchPaths),'', 'Review untracked research files')
}
const sha=draft?'0'.repeat(40):git('log','-1','--format=%H','--',...researchPaths)
assert.match(sha,/^[\da-f]{40}$/)
const docs=new Map()
function source(path, range=null){
  assert.match(path,/^(?:projects|lean)\/[a-zA-Z0-9._/-]+\.(?:lean|tex|md)$/)
  assert(!path.includes('..'))
  if(!docs.has(path)){
    const value=input(path)
    if(!draft)assert.equal(value.trimEnd(),git('show',sha+':'+path).replaceAll('\r\n','\n'),path)
    docs.set(path,value)
  }
  let url=repo+'/blob/'+sha+'/'+path
  if(range){
    const [start,end]=range.split('-').map(Number)
    const length=docs.get(path).trimEnd().split('\n').length
    assert(start>0&&(end||start)<=length&&(!end||end>=start),path+' line '+range+' of '+length)
    if(path.endsWith('.md'))url+='?plain=1'
    url+='#L'+start+(end?'-L'+end:'')
  }
  return url
}
const pin=formal?JSON.parse(input('lean/lake-manifest.json')).packages.find(p=>p.name==='mathlib').rev:null
if(formal)assert.match(pin,/^[\da-f]{40}$/)
const version=formal?input('lean/lean-toolchain').trim().split(':v').at(-1):''
const roots=config.namespaces||[namespace]
assert(!formal||roots.every(ns=>/^[A-Z][A-Za-z]+$/.test(ns)))
const base='lean'
assert.equal(existsSync('lean'),formal)
const files={}
// Retain newlines while skipping nested block comments, line comments and strings.
// The one-import-per-line grammar is checked against the sources in this repository.
function strip(src){
  let out='', depth=0, quoted=false
  for(let i=0;i<src.length;i++){
    const c=src[i], pair=src.slice(i,i+2)
    if(c==='\n'){out+='\n';continue}
    if(!quoted&&pair==='/-'){depth++;i++;out+=' ';continue}
    if(depth){if(pair==='-/'){depth--;i++}continue}
    if(!quoted&&pair==='--'){const j=src.indexOf('\n',i);if(j<0)break;i=j-1;continue}
    if(quoted&&c==='\\'){i++;continue}
    if(c==='"'){quoted=!quoted;continue}
    if(!quoted)out+=c
  }
  assert(!depth&&!quoted)
  return out
}
const modulePath=k=>'lean/'+k.replaceAll('.','/')+'.lean'
if(formal)for(const namespace of roots)for(const relative of readdirSync(base+'/'+namespace,{recursive:true}).map(s=>s.replaceAll('\\','/')).filter(s=>s.endsWith('.lean')).sort()){
  const key=namespace+'.'+relative.slice(0,-5).replaceAll('/','.')
  const name=modulePath(key)
  const src=strip(input(name))
  const imports=[]
  for(const line of src.split('\n')){
    if(!/^\s*(?:(?:private|public|meta)\s+)?import\b/.test(line))continue
    const match=line.match(/^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9._']+)\s*$/)
    assert(match,'Unsupported import in '+key+' '+line)
    imports.push(match[1])
  }
  const defs=Array.from(src.matchAll(/^(?:@\[[^\]]+\]\s*)?(?:noncomputable\s+|protected\s+)?(?:def|theorem|lemma|structure|inductive|abbrev)\s+([^\s:({\[]+)/gm),m=>m[1]).filter(x=>x.length<64)
  files[key]={path:source(name),owner:config.credits?.[key]||'gpt',symbol:key.split('.').at(-1),
    state:'published',scope:config.name+' · '+imports.length+' direct import'+(imports.length===1?'':'s'),deps:[...new Set(imports)],defs}
}
for(const {deps} of Object.values(files)){
  for(const key of deps)if(!Object.hasOwn(files,key)){
    assert(/^Mathlib(?:\.|$)/.test(key),'Missing import '+key)
    const rel=modulePath(key).slice(5)
    files[key]={path:'https://github.com/leanprover-community/mathlib4/blob/'+pin+'/'+rel,owner:'lib',state:'reference',symbol:key.split('.').at(-1),scope:'mathlib · '+pin.slice(0,8),deps:[],defs:[]}
  }
}
const done=new Set(),pending=new Set()
function visit(k){
  if(done.has(k))return
  assert(!pending.has(k),'Cycle at '+k)
  pending.add(k)
  files[k].deps.forEach(visit)
  pending.delete(k)
  done.add(k)
}
Object.keys(files).forEach(visit)
const graph={...research({source,files,config,entries:JSON.parse(asset('topics.json'))}), files}
assert(graph.concepts[start])
if(formal)assert(files[firstFile])
const {concepts,charts}=graph
const edges=charts[0].edges
for(const k in concepts){
  const n=concepts[k]
  assert(n.tag&&n.owner&&n.note&&n.links.length&&edges.some(([a,b])=>a===k||b===k),k)
  if(n.file)assert(files[n.file],n.file)
  for(const f of n.extras)assert(files[f],f)
}
assert.equal(new Set(edges.map(([a,b])=>a+' '+b)).size,edges.length)
attach(graph,JSON.parse(asset("unnamed.json")))
const data=JSON.stringify({sha,name,start,firstFile,mathlib:pin,graph}).replaceAll('<','\\u003c')
const app=asset('space.js')+'\n'+asset('app.js')
const style=asset('theme.css')+'\n'+asset('space.css')
new Script(app)
assert(!/<\/script/i.test(app)&&!/<\/style/i.test(style))
const hash=createHash('sha256').update(app).digest('base64')
const esc=s=>s.replaceAll('&','&amp;').replaceAll('<','&lt;').replaceAll('>','&gt;').replaceAll('"','&quot;')
const list=(title,vals,describe)=>!vals.length?'':'<details><summary>'+title+' · '+vals.length+'</summary><ul class="grid">'+vals.map(x=>'<li>'+describe(x)+'</li>').join('')+'</ul></details>'
const ix=list('Research topics',Object.keys(concepts).filter(k=>!concepts[k].masked).sort(),k=>{
  const c=concepts[k]
  return `<a href="#research/${k}">${esc(c.label)}</a><small>${esc(c.tag)}</small><p>${esc(c.note)}</p><a href="${c.links[0][1]}">Source ↗</a>`
})+list('Research connections',edges.filter(e=>e[2]!=='context'),([a,b,t,msg,u])=>`<a href="#research/${a}">${esc(concepts[a].label)}</a> → <a href="#research/${b}">${esc(concepts[b].label)}</a><small>${({proof:'Proof step',method:'Comparison',idea:'Question'})[t]}</small><p>${esc(msg)}</p><a href="${u}">Evidence ↗</a>`)+
list('Lean modules and direct library entries',Object.keys(files).sort(),k=>`<a href="#lean/${k}">${esc(k)}</a><small>${files[k].owner==='lib'?'Library entry':files[k].deps.length?'Imports '+esc(files[k].deps.join(', ')):'No direct imports'}</small><a href="${files[k].path}">Source ↗</a>`)+
list('Unnamed topics',Object.entries(concepts).filter(([,n])=>n.masked),([k,n])=>`<a href="#research/${k}">${k}</a><small>${({candidate:'Candidate',working:'In progress',review:'Under review',internal:'Unreleased'})[n.state]}</small>`)+
list('Unnamed modules',graph.labels.modules,k=>`<a href="#lean/${k}">${k}</a><small>${graph.expanded[k].deps.join(', ')}</small>`)
let html=asset('template.html')
for(const [key,value] of Object.entries({
  REPO:repo,STATUS:repo+'/blob/main/STATUS.md',NAME:name,FIELD:field,
  ICON:asset('symbol.svg'), SOURCE:repo+'/tree/'+sha, REV:sha.slice(0,8),
  SUBTITLE:formal?' <span>&amp; Lean dependencies</span>':'',
  TOOLCHAIN:formal?'<span class="dot">·</span>Lean '+version:'',
  FILEVIEW:formal?'<p>The file view covers every implementation module in the Prism and Gpt libraries under <a href="'+repo+'/tree/'+sha+'/'+base+'">'+base+'</a> and each directly imported mathlib entry. The count excludes the umbrella import, axiom checks and library internals. Unnamed modules are counted separately.</p>':'<p>The public proofs in this edition are written arguments. No Lean certificate is claimed.</p>',
  LICENCE:repo+'/blob/'+sha+'/LICENSE',INDEX:ix,'SCRIPT-HASH':hash
}))html=html.replaceAll('<!--'+key+'-->',()=>value)
html=html.replace('/*DATA*/',()=>data).replace('/*STYLE*/',()=>style).replace('/*APP*/',()=>app)
assert(!html.match(/<!--[\w-]+-->|<script\s+src|@import\s|<iframe/i))
assert.deepEqual(JSON.parse(html.match(/<script type="application\/json" id="data">(.+?)<\/script>/)[1]).graph,JSON.parse(JSON.stringify(graph)))
mkdirSync(dest,{recursive:true})
const save=(name,text)=>writeFileSync(resolve(dest,name),text?text.trimEnd()+'\n':'')
save('index.html',html+'\n')
save('.nojekyll','')
for(const kind of formal?['research','lean']:['research'])save(kind+'.svg',preview(graph,kind,config))
const modules=Object.values(files).filter(f=>f.owner!=='lib').length
const imports=Object.values(files).reduce((sum,f)=>sum+f.deps.length,0)
console.log({sha,topics:Object.keys(concepts).length,connections:edges.length,modules,external:Object.keys(files).length-modules,imports,counts:graph.inventory})
