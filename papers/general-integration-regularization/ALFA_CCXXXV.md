# Alfa CCXXXV · stały prostokąt dla sumy skończonej

17 grudnia 2026 · [Reguły Z, T, W](ALFA_CCXXXIII.md) · [Zakres zewnętrzny](ALFA_CCXXXIV.md) · [Macierz](ALFA_CCXXXVI.md)

**Teza.** Dla $\theta\le\theta_1<1$, $h/(4\log(1/h))\le s\le C_s h$ podajemy konstrukcję z obliczalnymi osłonami. Wymaga skończoności sumy. W szczególności nie przenosimy jej na pełną theta. Normalizacje $D,\mathcal L,W,M$ są z [XXXVI](ALFA_XXXVI.md). Używamy innego pomocniczego odcięcia, zachowując dokładną macierz, fazy i główne amplitudy.

## 1. Odcięcie i odtworzenie skoku

Niech $w=u+iV'$, $x$ jak w (36.1). Wybieramy $X_c=3/4$, małe dodatnie wymierne $d,Y$ z $d^{k_-}<1/8$ i $Y<1/32$. Na prostokącie $[-d,X_c]+i[0,Y]$ punkt $x$ ma moduł $\le 4/5$, więc
$$
 |\theta+(1-\theta)x|\le 1-(1-\theta_1)/5 .
$$
Dla każdego jednomianu i całej sumy daje to, po normalizacji z (36.1),
$$
 |h(x)|\le C q^j\exp(C e^{\omega L}),\qquad \omega=(1-(1-\theta_1)/5)^{k_-}<1 .
$$
Stałe dostajemy przez sumę modułów współczynników, $|c|/b_0$, stopnie i $\max a_j$. Z $L\le X+\log(E/a_1)$ dostajemy koszt w logarytmie mniejszy niż każdy zadany dodatni ułamek $q/(1+X)^j$ przez W. Ta sama reguła obowiązuje z odpowiednio większym $\omega<1$ na każdym użytym zbiorze $|x|\le1-c$. Wybieramy stały promień $R>0$ dysków wokół prawego pionu tak, by nadal $|x|<9/10$, $\Re x>1/2$.

W (36.6) stosujemy teraz $N=\lfloor\gamma q\rfloor$ z $\gamma>0$ tak małym, by $\gamma/(R\inf |w|)<1/4$ na drogach i rurach poniżej. Dolną granicę wystarczy wziąć z CCXXXIII §3 dla $K$, połowy minimalnego $b$ i małych przesunięć. Nie zależy od przyszłej wysokości pionów. Dla górnej połowy $w$ przenosimy dolną granicę całki z $X_c$ do $X_c+iY$. Po $N$ całkowaniach przez części na pionie początkowym dolne wyrazy kasują dokładnie $J_N$. Po wyłączeniu $e^{quX_c}$ i osłony $h$ z dysków koszt pozostałego pionu jest co najwyżej
$$
 Y\left(\frac{\gamma}{R|w|}\right)^N+
 \frac{2}{q|w|}e^{-qV'Y}. \tag{235.1}
$$
Używamy $j!\le N^j$ dla $j\le N$. W reszcie od 0 do $X_c$ pion z przeciwną orientacją i $-J_N$ dają przeciwny wkład. Wysokości i $N$ są wspólne dla wszystkich składników i nie zależą od $\theta$.

Jak w [XXXVII §1](ALFA_XXXVII.md) przenosimy resztę na $K+\varepsilon^5$ i piony z końców do nieskończoności. W górnej połowie piszemy całkę od 0 do $X_c$ jako drogę od $-d$ w górę, w prawo i w dół po trzech bokach prostokąta, pomniejszoną o całkę od $-d$ do 0 po górnym brzegu. Małe półkole w punkcie rozgałęzienia znika przez ograniczoność. W dole bierzemy sprzężenie.

- Na poziomym boku koszt wykładniczy na jednostkę $q$ wynosi najwyżej $D+u X_c-V'Y$. Na przesuniętym łuku $D=-u+O_*(\varepsilon)$ przez (36.1) i ograniczone pierwsze pochodne po prawej. Zatem mamy stały ujemny zapas, bo $u+V'\ge c>0$. Na pionach do ustalonej wysokości $D=O_*(\varepsilon)$ z (36.2), $a=O_*(\varepsilon)$ i $V'\ge b$. Dalej działa (233.2) z $s\le C_s\varepsilon$. Pozostawiamy połowę $V'Y$ dla całkowalności na pionach. Te same osłony obejmują górne wyrazy (235.1). Dla reszty w (235.1) mamy $D+u X_c\le C\varepsilon$, więc wystarcza $N\ge\gamma q/2$ i odpowiednio małe $\varepsilon$. Przy $V'\ge V_0$ zachowujemy także $-2s\log V'$.
- Dla lewego pionu $x=-d+iy$ **obracamy drogę w zmiennej $w$** od $w_0=x_K(0)+\varepsilon^5$ do dodatniej półosi. Na łuku w nieskończoności $u,V'\ge0$ i $\Re(wx)\le0$, a najwyższy moment daje co najwyżej $|w|^{-2qs-2}$ przed uwzględnieniem długości. Tak samo obracamy drogę dla $-d\le x\le0$. Na lewej krawędzi po obrocie potrzebujemy $D(u)-du$. Graniczne $D$ po prawej od łuku rośnie ściśle do zera przez $\sqrt{1+4/u^2}-1>0$. Na stałym odcinku Z daje stały ujemny zapas, przy końcu używamy prawego przedłużenia. Na dużej osi z (36.3) mamy $D(u)\le C\varepsilon+C/u-2s\log u$. Wybieramy początek tak, aby została co najmniej strata $du/2$. Zatem cały lewy pion jest zaniedbywalny. Długości i osłony są jednostajne również dla $y=0$.
- Po zsumowaniu brzegów na $[-d,0]$ zostaje różnica $(-h_++h_-)/(2\pi i)=-\Im h_+/\pi$. Na osi $e^{-iq\Im\ell}=(-1)^p$. Otrzymujemy zatem dokładnie miarę (37.1) z dolnym końcem **$-d$**. Przy $\rho_0=\theta/(1-\theta)\ge d$ znika. Obrót wykonywaliśmy dla momentów przed normalizacją. Wymiana całek jest dozwolona przez poprzednią potęgę i ograniczoność dróg w $x$ przy stałym $q$.

Wszystkie odrzucone tu koszty po normalizacji dają $O_*(q^{-N'})$ dla dowolnego zadanego $N'$ przez W, również przy wadze $(1+|w|)^5$. Na pionach wystarczy wziąć $qs\ge10$ i całkować pozostałą potęgę. Dla $w_0$ oraz przesuniętego wykresu odległość od $K$ wynosi co najmniej $c\varepsilon^5$ przez osłonę nachylenia.

## 2. Transformata od prawego boku

Dla wszystkich wag pracujemy osobno. Na ustalonej skończonej drodze uwzględniamy łuk $K$, piony do wysokości $V$, drogi §3 i rurę przy $K$ oraz pionach o promieniu $c_2\varepsilon$ z $c_2<c_a/4$. Zachowujemy $\Re w>0$. Po wyłączeniu $e^{\Delta_j L-qV[B_j]}$ otrzymamy (41.2) z błędem $O_{\rm pol}(q^{-1/5})$. Dla stałych wysokości powyżej końca wystarczy to dla ograniczenia wagi po normalizacji.

Używamy drogi [XX §1](ALFA_XX.md)
$$
 z=z_j+t-i\min(t,1)/10,\qquad -b_*/\varepsilon\le t\le R_* .
$$
Tutaj $z_j$ jest siodłem wagi $j$. Przy górnym $w$ lewy koniec ma
$$
 x_-=1-(1-i/10)b_*+O_*(b_*^2+\varepsilon).
$$
Wybieramy $b_*>0$ tak małe, by $|x_-|<1-b_*/2$, $\Im x_->b_*/20$ po zwiększeniu progu. Rozwinięcie wynika z $1/(\varepsilon L)=k(1-\theta)$ i T. Łączymy $X_c+iY$ wprost z $x_-$. Na tym odcinku działa osłona $|x|\le1-c$ i otrzymujemy wykładniczy spadek przez $u+V'\ge c$. Dla (235.1) oraz łącznika można teraz zamiast $D$ użyć $-\Re(w+\varepsilon F_j)=-u+O_*(\varepsilon)$, gdzie $F_j=wH_L(z_j)-e^{z_j+B_j}$. W szczególności nie porównujemy dwóch dużych przybliżeń na samej drodze odniesienia.

Spadek od siodła po podzieleniu przez $|w|$ dla granicznego $H_L(z)=z$ ma współczynniki
$$
 e^t\cos b_t-1-t,\quad e^t\sin b_t-b_t,\qquad b_t=\min(t,1)/10
$$
przy cosinusie i sinusie argumentu $w$. Dla $t\ne0$ oba są dodatnie przez rachunek XX §1. Z i T dają dolną granicę przez $c\min(t^2,|t|)$ po wyłączeniu $t^2$ przy zerze, a przy $t\le-4$ wystarcza $|t|/20$ dla obu. Dla $t\ge1$ sprawdzamy tylko do ustalonego $R_*$. Dokładna faza ma przy przyroście $z-z_j=\Delta$ postać
$$
 w H'_L(z_j)(\Delta+1-e^\Delta)
 +w\big(H_L(z_j+\Delta)-H_L(z_j)-H'_L(z_j)\Delta\big).
$$
Drugi składnik ma moduł $\le C |w||\Delta|^2/L$, a $H_L'(z_j)=1+O_*(1/L)$. Na długiej lewej części wystarczy $|t|/L\le k_+ b_*$. Na prawej części przyjmujemy najpierw $R_*$ tak duże, by na powrocie pionowym w $z$ dominował ujemny wyraz wykładniczy. Istotnie $|\Im z_j-1/10|<\pi/2-1/20$ po T, a $H_L$ ma wzrost wielomianowy na prawo. Po powrocie na oś zachowujemy połowę tego zaniku jak w CCXXXIV. Zmniejszamy $b_*$ po wyborze $R_*$. Na lewo $\Re(1+z/L)>1/2$, a $x$ pozostaje w otoczeniu dodatniej osi, więc deformacja nie przecina rozcięcia. Gauss z CCXXXIV §1 z $N_*=q\varepsilon$ daje (41.2), z gałęzią pierwiastka od dodatniej osi. Przy małym ujemnym argumencie $w$ stosujemy odbicie. Tę samą formułę otrzymujemy na osi przez analityczność.

**Wysokie piony.** Wybór $V$ poprzedza stałe z poprzednich dwóch akapitów. Dla $u=a$ lub $a+\varepsilon^5$ przechodzimy z $X_c+iY$ do $x(-b'/\varepsilon+i/10)$ z małym ustalonym $b'>0$, niezależnym od $V$. Na łączniku $|x|\le1-c$ i $\Im x\ge c'\varepsilon$ przez T. Od tego punktu poziomo w $z$ stosujemy dowód CCXXXIV §2 dla drugiego obszaru, używając $a+\varepsilon^5\le C\varepsilon$, $1-b'/(\varepsilon L)>1/2$ i (233.2). Po normalizacji koszt obu fragmentów poza wielomianem jest najwyżej
$$
 \exp(q(C'\varepsilon-c'\varepsilon V'-2s\log V')) .
$$
Na łączniku powiększamy $C'$ po W, by włączyć osłonę na $|x|\le1-c$. Koszt pionu (235.1) był już uwzględniony. Wybieramy $V>V_0$ z $c' V>C'+2$. Wystarczy do pięciu pochodnych. W szczególności dla pierwszej wagi można przyjąć cały skończony pion do $V$ w macierzy odniesienia.

## 3. Siodła pozostałych wag

Przy $j\ge2$ stosujemy $S_j=\varphi-(V[B_j]-V[0])$, $U_j=\Re S_j(w_{*,j})$ i drogę [XLI §3](ALFA_XLI.md). Przypominamy sprawdzenia potrzebne do obliczenia stałych. Współczynniki przy końcu wyznaczamy w karcie $w=A+i\xi^2$ z [XVIII §1](ALFA_XVIII.md) przez T z $\delta/\varepsilon=-s/\varepsilon\in[-C_s,0]$.

1. Wybieramy małe $\kappa>0$ i $D_j=\Re w_{*,j}-a+\kappa(\Im w_{*,j}-b)$, z $D_j/\varepsilon^2\to\kappa B_j^2>0$. Bierzemy maksimum $x_K+\varepsilon^6,a+D_j$ poniżej $b$, a powyżej $a+D_j-\kappa(V'-b)$ do $V'-b=\varepsilon^{3/2}$. Potem wracamy poziomo do pionu $a$. Odległość od $K$ wynosi $\ge c\varepsilon^6$ przez ograniczone nachylenie i kierunek wyjścia.
2. Przy $0\le x=(V'-b)/\varepsilon^2\le R_1$ stosujemy drugą pochodną profilu z XX §2. Po wyłączeniu $\varepsilon^3$ jest ona w granicy równa
$$
 -\tfrac12\Im\big((1+i\kappa)^2/\sqrt{x+i\kappa(x-B_j^2)}\big)<0.
$$
Z daje jednostajny ujemny zapas na tym odcinku. Dokładne siodło zeruje pierwszą pochodną. Poniżej $b$ na pionie $a+D_j$ podzielona przez $\varepsilon$ pochodna po wysokości ma dodatnią dolną granicę, bo $\Im\sqrt{x-iD_j/\varepsilon^2}<0$ dla ograniczonych $x\le0$. Zakres $x$ jest ograniczony przez dolne nachylenie wykresu przy końcu. Na przesuniętym łuku $C_j'=B_j\varepsilon+O_*(\varepsilon^2)$, przy końcu $|w-A|\le C(\Re w-a)$, a $\Re\varphi=O_*(\varepsilon^6)$. Dostajemy stratę $\ge c\varepsilon^3$ od $U_j$, używając $U_j+\Re C_j(A)=O_*(\varepsilon^4)$. Z dala od końca działa stała dolna granica $\Re w-a>0$.
3. Dla $\tau=V'-b\ge R_1\varepsilon^2$ do powrotu, na prostej bez przesunięcia, wyraz $\Re\varphi$ ma spadek $\ge c\tau^{3/2}$ przez kierunek $1+i\kappa$ w karcie. Koszty zmiany wynoszą $\le C(\varepsilon^2\sqrt\tau+\varepsilon\tau+\varepsilon^4)$ przez T i $|\varphi'|\le C\sqrt{\tau}$ na przesunięciu. Bierzemy $R_1$ tak duże, by $C(1/R_1+1/\sqrt{R_1}+1/R_1^{3/2})<c/2$, przed stosowaniem punktu 2. Na powrocie $\partial_u\Re S_j>0$ przez dodatnią część rzeczywistą pierwiastka rzędu $\sqrt{\tau}$ i błąd $O_*(\varepsilon)$. Na pionie do $V$ spadek względem $U_j$ jest $\ge c\varepsilon\tau^{3/2}-C(\varepsilon^2\tau+\varepsilon^4)$ przez CCXXXIII §3 i $|\Im C_j'|\le C\varepsilon^2$. Dla $\tau\ge\varepsilon^{3/2}$ iloraz błędów przez $\varepsilon\tau^{3/2}$ jest $\le C(\varepsilon^{1/4}+\varepsilon^{3/4})$.
4. Przy $qU_j\le C X$ zostawiamy okna $|V'-\Im w_{*,j}|\le q^{-2/5}$ i odbicia. Strata na brzegu w wykładniku to co najmniej $c q^{1/5}/\varepsilon$, dalej działa minimum wcześniejszych osłon. W daje $O_*(q^{-N'})$ dla dopełnienia przy każdym zadanym $N'$, z wagą $(1+|w|)^5$. Przy $U_j\le-c\varepsilon^3$ dotyczy to też okien. W pozostałych oknach Gauss z CCXXXIV §1 ma błąd $O_{\rm pol}(q^{-1/5})$, bo trzecia pochodna jest ograniczona przez T na dysku promienia $c\varepsilon^2$ w tej samej karcie. Stosujemy ten błąd względem modułu głównego czynnika po wyłączeniu fazy siodła. Moduł ujemnej krzywizny i jej część rzeczywista są porównywalne z $1/\varepsilon$ w parametrze wysokości. Główna masa pomnożona przez przekątną $K_*$ wynosi $z_j=\exp(H_j+i\Theta_j)$ z XLI §4, gdzie teraz $z_j$ oznacza amplitudę. Istotnie $dw/(2\pi i)=(1+i\kappa)dV'/(2\pi)$ i krzywizna Gaussa wynosi $(1+i\kappa)^2S_j''$. Daje to dokładnie czynnik $\mathcal Z_j$ z XVIII §1 z amplitudą (41.2). Przekątna wynosi $ig'(w_{*,j})/\mathcal D(w_{*,j})^2$ i po pomnożeniu przez $\varepsilon^2$ ma niezerowy limit. Wariacja okien jest więc $O_{\rm pol}(1)$, gdy $|z_j|\le2$.

## 4. Okno skoku

Na fragmencie ujemnego brzegu z niezerowym skokiem mamy $|\theta+(1-\theta)x|\le d$. Stąd osłona §1 z $\omega<1/8$ daje $\log^+|h_+|\le C q^{1/4}$ po W. Poza $0<-x-\rho_0\le q^{-1/2}$ występuje czynnik $e^{-u\sqrt q}$ pochłaniający ten koszt. W krótkiej części stosujemy szereg $F$ w zerze z T na dysku jednostkowym, dzieląc resztę przez dodatnią dolną granicę $|\beta\sin(\pi nk)|$. Daje to (37.5) ze względnym błędem $O_{\rm pol}(q^{-k_-/2})$. W zerowym czasie brakujący ogon w całce gamma za $u\sqrt q$ jest wykładniczo mały, bo $u\ge w_0\ge c$. W ruchomym czasie wystarcza osłona z góry przez pełną całkę z czynnikiem $e^{-qu\rho_0}$.

Przy $1/u$ małym (36.3) daje $uD_0'=-2s+(2+O_*(\varepsilon))/u+O_*(1/u^2)$. Przez T w $1/u$ otrzymujemy $1/u_*=s(1+O_*(\varepsilon))$, $D_0''(u_*)=-2s^3(1+O_*(\varepsilon))$ oraz (38.2). Resztę po odjęciu $2s\log s$ liczymy jako funkcję analityczną. Na $[u_*/2,2u_*]$ z dodatniej dolnej granicy pochodnej $uD'_0$ względem $1/u$ wynika strata $c s^3(u-u_*)^2$. Dalej do dużej stałej po lewej i do nieskończoności po prawej dostajemy stratę $cs$, na prawym ogonie dodatkowo $uD'_0\le-cs$. Na pozostałym zwartym odcinku stosujemy stały zapas jak w §1.

Wystarczy rozważać $\rho_0<d$. Na dużej osi z T w (36.3) i $\partial_\theta L=L/((1+L)(1-\theta))$ mamy $|\partial_\theta(D_\theta+2s\log u)|\le C h$. Wymuszamy $Ch\le u/2$. Zatem $D_\theta-u\rho_0\le D_0-u\theta/2$. Na zwartym odcinku obowiązuje wspólny ujemny zapas bez porównywania przez ruchomy łuk. Jeżeli $Z(p,q)\le h^{-M}$ przy danym $M$, z (38.4) mamy $qd_0\le C X$ z obliczalnym $C$, bo $1/s$ i $1/h$ mają osłony wielomianowe w $X$. Dopełnienie okna $|u-u_*|\le q^{-2/5}$ ma koszt $O_*(q^{-N'})$ dla każdego zadanego $N'$ przez W ze stratą $c q^{1/5}s^3$. Za $2u_*$ całkujemy po podstawieniu $u=2u_* z$, zachowując $z^{-cqs}$, także z pięcioma potęgami $u$.

Na oknie Gauss z CCXXXIV §1 i (37.6) po pomnożeniu przez $\kappa_0(u_*)$ dają dla $\theta=0$ masę $(-1)^{p+1}\sigma Z$ z błędem względnym $O_{\rm pol}(q^{-\delta})$, $\delta=\min(1/5,k_-/2)$. Przekątna jądra ma znak ujemny. Dla $\theta>0$ definiujemy $Z_\theta$ przez całkę z $\kappa_\theta$ razy moduł miary na krótkiej części okna jak w (38.6). Różnicę między $\kappa_\theta(u)$ i wartością w środku ograniczamy przez T. Stosunki $\kappa_\theta/\kappa_0$ i $(T_0(\theta)-t)^\mu N_0(0)/(T_0(0)^\mu N_0(\theta))$ są obliczalnie ograniczone przez stałą $C$ dla $\rho_0\le d$, bo po wyjęciu $u^{-2}$ pierwsza funkcja ma dodatnią granicę. Otrzymujemy
$$
 0\le Z_\theta\le C Z\exp(-q u_*\theta/4),\qquad
 \|\mu_b\|_{\rm okno}\le C(1+X)^j Z. \tag{235.2}
$$
Stała $C$ wystarczy, nie potrzeba tu błędu względnego jednostajnego w $\theta$. Te osłony obejmują oba zakresy czasu wykorzystywane w C6.
