# Alfa CLXIX · suma faz na krótkim łuku

17 grudnia 2026 · B · [Problem odstępów](ALFA_CLXVIII.md) · [Zastosowanie](ALFA_CLXX.md)

**Lemat.** Niech $T=\log r$, $1\le n=\exp(o(T))$, $t_1=0$, $t_j\ge0$. Na prawej półpłaszczyźnie kładziemy
$$
 P(w)=\sum_{j=1}^n e^{-t_j w}.
$$
Dla ustalonych $a<b$, $C>0$ i dowolnego ciągłego wykresu $\Gamma=\{x(y)+iy:a\le y\le b\}$, $0\le x(y)\le C$, zachodzi
$$
 \max_\Gamma |P|\ge n^{-K}, \qquad K=K(a,b,C)<\infty .\tag{169.1}
$$
Nie zakładamy dolnego ograniczenia na $x$, rozdzielenia parametrów, ani ograniczenia ich maksimum.

**Dowód.** Dla $u=\log(|P|/n)$ mamy $u\le0$ w domkniętej półpłaszczyźnie, $u(1)\ge-\log n$. Jeśli $u\le-H$ na wykresie, to w obszarze $x(y)<x<L=C+3$, $a<y<b$, zasada maksimum dla funkcji podharmonicznych daje
$$
 u(x+iy)\le-H
 \frac{\sinh(\pi(L-x)/(b-a))}{\sinh(\pi L/(b-a))}
 \sin\frac{\pi(y-a)}{b-a}.
$$
Prawa strona jest harmoniczna, zerowa na trzech prostych bokach i co najmniej $-H$ na wykresie. Na ustalonym małym dysku o środku $C+1+i(a+b)/2$ otrzymujemy $u\le-cH$. Łączymy środek odcinkiem z 1. Wybieramy wspólny promień $\rho>0$ tak, by pierwszy dysk promienia $\rho$ mieścił się w poprzednim, a wszystkie dyski promienia $4\rho$ były w prawej półpłaszczyźnie. Z oszacowania na okręgach $\rho,4\rho$ przez interpolację liniową w logarytmie promienia mamy na dysku $2\rho$ połowę ujemnego zapasu. Przesuwamy środek o najwyżej $\rho$. Po stałej liczbie kroków $u(1)\le-c'H$. To daje (169.1), także dla $n=1$.

**Wybór na siatce.** Niech $w_r(h)$ na stałym odcinku zbiega w $C^1$ do łuku z niestałą częścią urojoną oraz $\Re w_r\ge T^{-A}$ z ustalonym $A$. Na mniejszym odcinku pochodna części urojonej ma stały znak i moduł oddzielony od zera. Wykresy pokrywają wspólne $[a,b]$. W punkcie z (169.1) mamy $|P|\ge r^{-o(1)}$. To samo zachodzi po zaokrągleniu $h$ z błędem $O(T^B/r)$, bo $|P'|\le n T^A/e$ na tej półpłaszczyźnie. Stałe $A,B$ mogą być dowolnie duże. Używając lekko mniejszego odcinka przed zaokrągleniem unikamy jego końców.

**Zakres.** Wystarcza normowanie dodatnią masą przy $t=0$ i suma modułów $r^{o(1)}$, jeżeli $|P(1)|\ge r^{-o(1)}$. Przy znakach dowolnych ten ostatni warunek może zawieść. Lemat daje wybór jednego poziomu w przedziale, a nie osłonę z dołu dla każdej siatki przy ustalonym poziomie.
