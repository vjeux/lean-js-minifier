let n=0,b=document.getElementById("button");b.addEventListener("click",()=>{b.textContent=++n>10?(n=0,"That is enough"):`Clicked ${n} times`})
