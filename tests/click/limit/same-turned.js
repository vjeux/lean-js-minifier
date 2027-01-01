let n=0,b=document.getElementById("button");b.addEventListener("click",()=>{n++;if(!(10<n))b.textContent="Clicked "+n+" times";else b.textContent="That is enough"})
