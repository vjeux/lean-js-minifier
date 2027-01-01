let n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;try{b.textContent="ab".repeat(2**30)}catch(e){b.textContent=e.name+" "+n}})
