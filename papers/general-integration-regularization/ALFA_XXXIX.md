# Alfa XXXIX · dwie skale przy zbliżeniu końców łuku

16 grudnia 2026 · [G07, punkt 1](STATUS.md) · [Geometria wyjściowa](ALFA_XXX.md) · [Zastosowanie](ALFA_XL.md)

**Wynik skalarny do audytu.** Dla pojedynczej wagi z [XXXII](ALFA_XXXII.md) przy stałym całkowitym $k\ge2$ zachowujemy mały parametr w równaniu końców. W skali $p/q=2+O(\varepsilon)$ odrzucenie go przed rozwiązaniem równania zmienia znak głównego wyrazu $b^2$. Poniżej badamy dokładny potencjał. Osobno w XL potrzebne są transformata i kontrola macierzy.

## 1. Równanie końców

Używamy oznaczeń [XXXI §1](ALFA_XXXI.md), w szczególności $q=m/2$, $\lambda=p/q$, $a_1e^L=q\varepsilon$, $1/L=k(1-\theta)\varepsilon$, $w$ na arkuszu od dodatniej półosi, $H(z)=kL((1+z/L)^{1/k}-1)$, $z_0=\log w+\log H'(z_0)$. Potencjał i jego pochodna to

$$
V=2\log w-w-\varepsilon(wH(z_0)-e^{z_0}),\qquad
V'=2/w-1-\varepsilon\log w+O(\varepsilon^2).
$$

Rozwinięcie obowiązuje na każdym ustalonym pierścieniu o dodatnim promieniu wewnętrznym, także do obu brzegów rozcięcia z osobna. Wystarcza tam ograniczony argument i twierdzenie o funkcji uwikłanej. Rozpatrujemy dowolny ciąg

$$
\varepsilon\to0,\qquad \lambda\to2,\qquad
h=2+2\varepsilon-\lambda\ge c\varepsilon,\quad c>0\ \text{ustalone}.
\tag{39.1}
$$

Kładziemy $A=a+ib$, $R=|A|$, $D_1=(R+a)/2$, $d=-a/R$, $\omega=b/R$, $C^2=(1-d)/2=D_1/R$. Z równań $J_0=0$, $J_1=2\lambda$ z [XVIII §1](ALFA_XVIII.md) otrzymujemy

$$
\begin{aligned}
2/R&=1+\varepsilon\log D_1+O(\varepsilon^2\log(1/h)),\\
\lambda&=(1+d)(1+\varepsilon R/2)+O(\varepsilon^2\log(1/h)),\\
D_1&=h(1+o(1)),\quad R=2+O(\varepsilon\log(1/h)),\qquad b^2=8h(1+o(1)).
\end{aligned}
\tag{39.2}
$$

**Istnienie.** Na prostokącie $h/2\le D_1\le 2h$, $|R-2|\le C_0\varepsilon\log(1/h)$ całkujemy po obwodzie sektora pierścieniowego obejmującego łuk koła od $\bar A$ do $A$ przez prawą stronę. Brzegi kątowe bierzemy w połowie odstępu końców od ujemnej półosi. Promienie można wybrać stałe, mały i duży. Na odcinkach radialnych $|T(\xi)|\gtrsim b+||\xi|-R|$, gdzie $T=\sqrt{(w-A)(w-\bar A)}\sim w$ na zewnątrz. Stąd koszt całkowania $|d\xi/T|$ wynosi $O(\log(1/h))$. Wzory na średnie $1/w,\log w,w\log w$ z XVIII stosują się przez kontynuację jak w XXX. Pierwszą linię daje $J_0$, drugą kombinacja $(J_1-aJ_0)/2$. Dla każdej pary próbnej oznaczmy dokładne reszty tych dwóch równań przez $E_0,E_1$ po prawej. Są ciągłe i mają podane osłony. Odwzorowanie

$$
R_{\rm new}=\frac2{1+\varepsilon\log D_1+E_0},\qquad
D_{1,\rm new}=\frac R2\left(2-\frac{\lambda-E_1}{1+\varepsilon R/2}\right)
$$

zachowuje prostokąt dla dużego $C_0$ i dostatecznie małych parametrów. Druga współrzędna jest $h+o(h)$ jednostajnie, bo $\varepsilon^2\log(1/h)=o(h)$. Punkt stały daje dokładne równania i $b^2=4D_1(R-D_1)$. Wystarczy istnienie, nie wybieramy ciągłej rodziny po $q$.

## 2. Pochodna na dwóch skalach

Piszemy $s=w/R$, $\alpha=\arg A$, $P(s)=\sqrt{1+2ds+s^2}$ od dodatniej półosi w sektorze $|\arg s|<\alpha$. Funkcje $G,\ell,\varphi=2G-\ell-V$ są z XXX §1, z prawą wartością na łuku i $\varphi(A)=0$. Obwód dobieramy tak, by obejmował potrzebny ustalony pierścień w sektorze, z odległością od punktów obliczeń co najmniej $c' b$. Przez (30.4) i osłonę reszty $V'$ w całce $J_{\rm in}$ dostajemy

$$
w\varphi'=2P+2\varepsilon w H_1+
 O(\varepsilon^2 |P|\log(1/h)/b),\qquad
2H_1=2\log\frac{1+s+P}{2 C\sqrt{s}}.
\tag{39.3}
$$

Symbol $H_1$ jest funkcją z (30.4), odrębną od $H$ w potencjale. Przy górnym końcu pierwiastek i logarytm rozumiemy przez kontynuację z sektora, przy dolnym przez odbicie. W szczególności $H_1=0$ w końcu, $H_1/P=O(1/b)$ w karcie promienia $c'b$ przez wzór z $\sinh H_1$. Na zwartych zbiorach w skali $w=a+bz$ mamy $H_1=O(1)$, z zachowaniem czynnika pierwiastkowego w zerze $P$. Wynika to również z $1+s=O(b)$ i $(1+s+P)(1+s-P)=4C^2s$. Dalej, gdy $|w-a|\gg b$, na arkuszu $T\sim w-a$ mamy $H_1=O(1+\log(|w-a|/b))$.

**Skala końców.** Przy $w=a+bz$ otrzymujemy na zwartych częściach prawego arkusza

$$
\frac{\varphi(a+bz)}{b^2}\ \longrightarrow\
-\frac12\int_i^z\sqrt{1+y^2}\,dy .
\tag{39.4}
$$

Granica z pochodnymi po wyłączeniu pierwiastka wynika z (39.3), $T=b\sqrt{1+z^2}$ i $\varepsilon=O(b^2)$. Pierwiastek jest dodatni na osi dodatniej. Na wyjściu $w=v A$, $v>1$, przyjmujemy kontynuację nad końcem, odpowiadającą w granicy $z=i-x$, $x>0$. Formuły lokalne zachowują się też w małych otoczeniach tych dróg przez zmianę obwodu lub analityczną kontynuację na tej samej stronie cięcia logarytmu.

**Skala zewnętrzna.** Na zwartych częściach oddalonych od $-2,0$ po prawej stronie przyszłego łuku, z kontynuacją w sektorze i na wyjściu, mamy $w\varphi'\to w+2$ oraz

$$
\Re\varphi\longrightarrow\Re w+2+2\log(|w|/2).
$$

Stałą sprawdzamy całkując od końca. Na skali pośredniej $b\ll |w-a|\ll1$ w otoczeniu kierunku $\pi/4$ dla $w-a$, jak również na promieniu wyjścia, zachodzi

$$
\varphi'=-(w-a)/2+o(|w-a|),\qquad
\varphi=-(w-a)^2/4+o(|w-a|^2).
\tag{39.5}
$$

Istotnie $T=(w-a)+O(b^2/|w-a|)$, wyraz z $H_1$ ma rozmiar $O(\varepsilon(1+\log(|w-a|/b)))$. Przy całkowaniu od miejsca o odległości $O(b)$ błąd początkowy to $O(b^2)$, dalej całka z poprawki pierwiastka kosztuje $O(b^2\log(|w-a|/b))$. Wszystkie są rzędów podanych w (39.5). Osłony pochodnych w skali odległości na gałęzi wewnętrznej wynikają z tego samego wzoru na nieco szerszym sektorze.

## 3. Złożenie łuku

W (39.4) piszemy $z=x+iy$. Przy $y>1$ część rzeczywista całki bez mnożnika $-1/2$ jest ujemna na $x=0+$ i ściśle rośnie do nieskończoności dla $x>0$, bo pochodna to $\Re\sqrt{1+z^2}>0$. Jest jeden wykres zerowy. Wychodzi z $i$ pod kątem $\pi/6$ przez lokalną potęgę $3/2$ i ma $x/y\to1$ przez całkowanie $\sqrt{1+z^2}=z+O(1/z)$. Na wyjściu $z=i-x$, $x>0$, pochodna części rzeczywistej całki po $x$ jest dodatnia, bo kontynuowany pierwiastek ma ujemną część rzeczywistą. Po włączeniu $-1/2$ jest to ścisły spadek fazy. Kąt w karcie Airy'ego na wyjściu ma graniczny moduł $\pi/6$.

Na zewnętrznej skali dla $\rho=|w|/2$ i $|\gamma|<\pi$ graniczna poziomica spełnia $\log\rho+1+\rho\cos\gamma=0$, z jednym pierwiastkiem w $(0,1)$, bo pochodna jest dodatnia, a wartości na krańcach mają przeciwne znaki. Przy górnym wejściu do $-2$ kierunek $w+2$ dąży do $\pi/4$ przez rozwinięcie kwadratowe. Na wyjściu $w=-2v$ dla $v>1$ mamy $2(1-v+\log v)<0$.

Dla ścisłości składamy te krzywe następująco. Ustalamy duże $M$ i małe $\eta$. Do $|w-a|=Mb$ stosujemy (39.4), kartę końca i twierdzenie uwikłane na pozostałym zwartym fragmencie. Od $|w-a|=\eta$ stosujemy zewnętrzną poziomicę. Między nimi w małym stałym klinie wokół $\pi/4$ część rzeczywista fazy podzielona przez $|w-a|^2$ jest bliska $-\cos(2\arg(w-a))/4$ razem z pochodną kątową. Błąd można uczynić dowolnie małym przez zwiększenie $M$ i zmniejszenie $\eta$ według osłon (39.5). Dostajemy jeden pierwiastek w klinie dla każdego promienia z pokrywaniem obu poprzednich fragmentów. W pobliżu $A$ krzywa odchodzi do wnętrza sektora $|\arg w|<\alpha$ przez kierunek $\pi/6$, na dalszej części lokalnej przez $y>1$. Na drugim końcu stosujemy odbicie. Otrzymujemy prosty łuk $K$ i radialne wyjścia o $\Im w\ge b$ na górnym wyjściu. Poza osią dodatnią rozróżniamy górną i dolną połowę. Na całym łuku $\pi-|\arg w|\gtrsim b$.

Zapas na wyjściu w odległości $t'$ od $A$ na dowolnej ustalonej części skończonej jest

$$
-\Re\varphi\gtrsim
\begin{cases}
 b^{1/2}(t')^{3/2},&0\le t'\le b,\\
 (t')^2,&b\le t'\le 1,\\
 1,&t'\ge1 .
\end{cases}
\tag{39.6}
$$

To kolejno (39.4) z kartą, (39.5) i granica zewnętrzna. Na zwartych przejściach stosujemy ścisłe nierówności powyżej. W szczególności nie potrzebujemy nierówności $\tau<\cot^2(\alpha/2)$ z (30.3) przy $\lambda>2$. Sumy wartości na brzegach i okresy $G$ wynikają z równań końców jak w XXX §4.

## 4. Koszt po normalizacji

Niech $D=\Re(2G-\ell)-2\log|w|$, $J=2G-2\lambda\log w$. Pokażemy na $K$ i obu wyjściach aż do nieskończoności

$$
\Re(J(w)-J(A))\le o(b^2).
\tag{39.7}
$$

Stosujemy prawe wartości na $K$. Odejmując pochodną potencjału i korzystając z (39.2)–(39.3), dostajemy na części ograniczonej

$$
w J'=2(P-s-d)+2\varepsilon w\log\frac{1+s+P}{2s}
 -\varepsilon R(1+d)+O(\varepsilon^2\log(1/h)/b).
\tag{39.8}
$$

Istotne jest skasowanie $\log D_1$ przez $2H_1$. Równość logarytmów najpierw sprawdzamy na osi dodatniej. Pozostałe po pierwszym składniki mają całkę modułu $O(\varepsilon)+o(b^2)$ na każdym ustalonym fragmencie oraz $o(b^2)$ do odległości $O(b)$. Rzeczywiście logarytm jest $O(1+|\log(b+|w-a|)|)$ z ograniczonym argumentem na tych drogach, a długość w każdym pierścieniu o promieniach $t',2t'$ względem $a$ jest $O(t')$ przez §3.

Na skali $|w-a|=O(b)$ po podzieleniu różnicy przez $b^2$ pozostaje zatem ta sama granica co dla $\varepsilon=0$ z tym samym $d$, po przeskalowaniu $w=Rs$. Poziomica i wyjście mają też te same granice przez (39.4). Dla $\varepsilon=0$ dokładnie $\Re(J(w)-J(A))\le0$ przez [XXX (30.8)](ALFA_XXX.md), gdyż w tamtym modelu $\lambda=1+d$. To wystarcza dla dowolnych ciągów z ograniczonym $|w-a|/b$.

Gdy $|w-a|/b\to\infty$ na części ograniczonej, w pierwszym wyrazie (39.8) dla $|s+d|\ge M\omega$ bierzemy

$$
2(P-s-d)=\frac{\omega^2}{s+d}+O(\omega^4/|s+d|^3).
$$

Całka z błędu względem $|ds/s|$ kosztuje $O(\omega^2)$ przez osłonę długości, a część rzeczywista całki głównej od odległości $M\omega$ to
$-(\omega^2/d)\log(|s+d|/\omega)+O(\omega^2)$ przez rozkład $1/(s(s+d))$. Wyraz ujemny dominuje. Dowodzi to (39.7) do dowolnego ustalonego dużego promienia.

**Do nieskończoności.** Dla $|w|$ dostatecznie dużego używamy obwodu o ustalonych promieniach z §1. W $2G'$ odejmujemy od $1/(\xi-w)$ stałą $1/(a-w)$, co wolno przez $J_0=0$. Dla części $V'-(2/\xi-1)$ po tej operacji mamy osłonę $O(\varepsilon/|w|)$ dzięki $\oint|\xi-a|\,|d\xi/T|=O(1)$. Dla $2/\xi-1$ całka z odjęciem jest dokładnie

$$
2/w-1+\frac{2T}{Rw}+\frac{T(2/R-1)}{a-w}
=\frac{2-2a/R}{w}+O(b^2/|w|^2),
$$

gdzie ostatnie rozwinięcie należy czytać po rozwinięciu $T=w-a+O(b^2/|w|)$.
Z (39.2) dostajemy $J'=O(b^2)$ na dużym ustalonym okręgu. Ponieważ w nieskończoności $J'=O_q(1/w^2)$ w sensie zaniku przy ustalonych parametrach, zasada maksimum dla $w^2J'$ daje $|J'|\le C b^2/|w|^2$ na zewnątrz. Zmiana na reszcie promienia jest $O(b^2)$, co pochłania ujemny wyraz logarytmiczny. To kończy dowód (39.7).

## 5. Odzyskany zapas

Przyjmijmy

$$
\gamma=2(\lambda-1)+\varepsilon^2,\quad
r_1=1+\varepsilon\log 2,\quad r_0=r_1-\varepsilon^2 .
$$

Dla $i=0,1$ na łuku i obu wyjściach

$$
D(w)+\gamma\left(\log\frac{\gamma}{r_i |w|}-1\right)+2\varepsilon
\le -2h+o(h)-\varepsilon^2\log(|w|/R).
\tag{39.9}
$$

Po wyłączeniu ostatniego logarytmu zmiana lewej strony względem końca to dokładnie (39.7). W samym końcu $D(A)=-\Re(A+\varepsilon(AH(z_0)-e^{z_0}))=Rd+\varepsilon R(\log R-1)+O(\varepsilon b+\varepsilon^2)$. Dalej $\gamma(\log(\gamma/R)-1)=-R+O((\gamma-R)^2)$, $-\gamma\log r_i=-2\varepsilon\log2+o(h)$ i $(\gamma-R)^2=o(h)$ przez (39.2). Pozostaje $-R(1-d)=-2D_1$. Także $-r_0|w|$ jest co najwyżej $\gamma(\log(\gamma/(r_0|w|))-1)$ z $\log z\le z-1$.

W (39.9) dodatnia poprawka $2\varepsilon$ pokrywa koszt osłony funkcji na powiększonym dysku w [XL](ALFA_XL.md). Ta nierówność odróżnia kontrolę całej drogi od samego obliczenia $b^2$ w (39.2). Gdy $h=o(\varepsilon)$, w szczególności po przejściu na drugą stronę $2+2\varepsilon$, dowód nie daje tej osłony.
