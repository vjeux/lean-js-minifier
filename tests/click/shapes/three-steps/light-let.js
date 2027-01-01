let t=e=>n.textContent=e,e=3,n=document.getElementById("button");t("Click me 3 times"),n.addEventListener("click",n=>e&&t(--e?e+" more":"Done"))
