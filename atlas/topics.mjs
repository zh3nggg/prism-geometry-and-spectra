// Proof and comparison links are editorial. Each one cites a passage at the pinned revision.
import assert from 'node:assert/strict'
export function research({source,files,config,entries}){
  const concepts={},edges=[]
  const citation=ref=>{
    const [path,range]=ref.split(':')
    assert(range&&/^[1-9]\d*(?:-[1-9]\d*)?$/.test(range),ref)
    return source(path,range)
  }
  for(const point of entries.topics){
    const {id,label,note,ref,file,grade,owner='gpt',extras=[]}=point
    assert(/^[a-z][a-z0-9-]*$/.test(id)&&!concepts[id])
    assert(['claude','gpt','open','lab'].includes(owner))
    assert(!file||files[file])
    assert(label&&note)
    const tag={L:'Lean verified',P:'Written proof',C:'Conditional',Q:'Open question',E:'Earlier result',D:'Definition'}[grade]
    assert(tag)
    if(grade==='L')assert(file)
    const links=[['Read the argument',citation(ref)]]
    if(point.also)links.push(['Endpoint argument',citation(point.also)])
    if(point.lean)links.push([grade==='L'?'Lean statement':'Lean input',citation(point.lean)])
    if(point.paper){
      assert(/^https:\/\/(?:arxiv\.org|doi\.org|hexagonmath\.org|github\.com)\//.test(point.paper))
      links.push(['Earlier work',point.paper])
    }
    concepts[id]={label,note,tag:grade+' · '+tag,state:grade==='Q'?'candidate':'published',links,owner,file,extras}
  }
  for(const [a,b,type,meaning,ref] of entries.edges){
    assert(concepts[a]&&concepts[b]&&a!==b,[a,b].join(' → '))
    assert(['proof','method','idea'].includes(type)&&meaning)
    edges.push([a,b,type,meaning,citation(ref)])
  }
  return {concepts,charts:[{id:'main',focus:config.start,edges}]}
}
