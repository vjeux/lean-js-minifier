// The sum is made before the click is counted.
var t=[0,0],b=document.getElementById("button");b.addEventListener("click",()=>{t[1]+=t[0]++,b.textContent=t.join(" / ")+" of 2"});
