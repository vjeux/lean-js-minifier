// The same without an observer, so no microtask runs.
let o=0,b=document.getElementById("button");b.addEventListener("click",()=>{b.setAttribute("data-state",o?"on":"off");o=!o})
