let n=0,b=document.getElementById("button");b.addEventListener("click",()=>{try{b.textContent="ab".repeat(2**30);n++}catch(e){b.textContent=e.name+" "+n}})
