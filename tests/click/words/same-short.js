let i=0,b=document.getElementById("button");b.addEventListener("click",()=>{b.textContent=["one","two","three","four","five"][i++],i%=5})
