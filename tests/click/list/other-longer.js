// The list has one element more, which nobody sees but by its length.
var t=[0,0,0],b=document.getElementById("button");b.addEventListener("click",()=>{t[1]+=++t[0],b.textContent=t.slice(0,2).join(" / ")+" of "+t.length});
