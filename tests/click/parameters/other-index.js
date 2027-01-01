// The function that the list calls takes its second argument, the index.
var n=0,b=document.getElementById("button"),s=(a,u)=>b.textContent=a+" "+u;b.addEventListener("click",()=>{s(++n,"clicks"),s([1,2,3].map((_,f)=>f*n).join(" and "),"feet")});
