// What is left until 100, without Math.abs, which is the same for the first two clicks.
var s=0,b=document.getElementById("button"),M=Math;b.addEventListener("click",()=>{var m=M.floor((s+=37)/60);b.textContent=m+`m ${s-60*m}s`;m=s/2;b.textContent=`${M.round(m)} ${M.ceil(m)} ${M.trunc(m)} `+(100-s)});
