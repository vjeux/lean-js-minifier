// Floor in place of ceil.
var s=0,b=document.getElementById("button"),M=Math;b.addEventListener("click",()=>{var m=M.floor((s+=37)/60);b.textContent=m+`m ${s-60*m}s`;m=s/2;b.textContent=`${M.round(m)} ${M.floor(m)} ${M.trunc(m)} `+M.abs(100-s)});
