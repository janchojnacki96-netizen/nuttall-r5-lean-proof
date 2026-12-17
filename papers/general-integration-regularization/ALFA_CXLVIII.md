# Alfa CXLVIII · najwyżej dwa maksima przy wspólnej pochodnej

17 grudnia 2026 · A · [Profil](ALFA_CXLIV.md) · [Certyfikat](check_alfa_cxlviii.py)

Na zwartym przedziale położeń z CXLIV przy małym dodatnim czasie piszemy $C(\theta)=\max_K B(x,b,\theta)>B_k$. Dla każdego ustalonego $k$ i tej karty, we wszystkich dostatecznie małych czasach różniczkowalności $C$ maksimum osiągają najwyżej dwie pary. Takie czasy mają pełną miarę, bo pochodne po czasie są jednostajnie ograniczone i obwiednia jest lipschitzowska. W każdym punkcie styku pochodna aktywnej funkcji musi być równa pochodnej obwiedni, przez porównanie z obu stron.

Używamy (77.1)–(77.2), $h=1-\theta$, $P=\pi/2$, $d=1-k$, $y=\tanh v$, $l=\cosh v$, $\alpha=\arccos y$. Przy ustalonych $h,C$ definiujemy
$$
 F(v)=l^3\alpha-y l^2-P l^3(1-hy)^d-hC y l^2.
$$
Równanie styku dla pochodnej to
$$
 F(v)=h^2 C'(\theta)v .\tag{148.1}
$$
Mamy $F(0)=0$. Pokażemy $F'''<0$ od zera do końca karty. Trzy różne dodatnie rozwiązania dałyby wraz z zerem cztery zera różnicy, co przeczy trzykrotnemu twierdzeniu Rolle'a. Przy danym $v$ zarówno położenie, jak i koszt są wyznaczone jednoznacznie.

## Kontrola trzeciej pochodnej

Składnik $-hC y l^2$ ma niedodatnią trzecią pochodną. Pozostałe badamy przy $h=1$. Dzieląc trzecią pochodną przez $l^3$ dostajemy
$$
 (21y+6y^3)\alpha-(12+15y^2)\sqrt{1-y^2}
 -P(1-y)^d Q<0,\qquad
 Q=t^3+(2+k)(1-y^2)(3t-2y),\quad t=(2+k)y-d .\tag{148.2}
$$
Istotnie $l^3(1-y)^d=l^{2+k}e^{-dv}$ ma pochodną logarytmiczną $t$, zaś $\alpha'=-1/l$ po $v$.

Pierwsza różnica jest ujemna. Dla $R=(12+15y^2)/(21y+6y^3)$ pochodna $R\sqrt{1-y^2}-\arccos y$ pomnożona przez $\sqrt{1-y^2}$ wynosi
$$
 4(1-y^2)^2(y^2-7)/(y^2(2y^2+7)^2)<0 .
$$
Różnica ma granicę zero w 1, a przy $y=0$ sprawdzamy (148.2) bez dzielenia. Dla $y\ge9/10$ mamy $t\ge 4/5$, $3t-2y>0$.

Dla $0\le y\le9/10$, $0\le k\le1/2$ dołączony certyfikat dzieli prostokąt na 175 domkniętych prostokątów o rozłącznych wnętrzach. Na $[a,b]\times[c,d_1]$ podstawia do $t$ dolny koniec $(2+c)a-1+c$, do $-2y$ wartość $-2b$, zaś mnożnik $(2+k)(1-y^2)$ ogranicza od góry przy ujemnym nawiasie i od dołu w przeciwnym razie. Jeśli dolna granica $Q$ jest nieujemna, wystarcza poprzedni akapit. W pozostałych polach korzystamy z
$$
 (1-y)^{1-k}\le1-(1-d_1)a,\quad
 \alpha\le355/226-\sum_{j=0}^{31}\frac{\binom{2j}{j}a^{2j+1}}{4^j(2j+1)} .
$$
Pierwsza osłona wynika z wklęsłości, druga z dodatnich współczynników arcusa sinusa i wzoru Machina dla $P$. Pierwiastek w ujemnym wyrazie zaokrąglamy w dół w $b$ do wielokrotności $10^{-12}$. Wszystkie rachunki są wymierne. Maksymalna głębokość podziału wynosi 10.

Na karcie możemy ustalić $v\le V<\infty$ z zapasem również dla małych czasów. Ścisła nierówność dla części niezależnej od $C$ na $[0,V]$ przechodzi przez ciągłość na $h$ bliskie 1. To kończy dowód. Nie jest potrzebna jednostajność przy $V\to\infty$.
