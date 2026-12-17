# Alfa XLI · małe potęgi i wpływ ostatniej wagi

16 grudnia 2026 · [G07, punkty 2, 4 i 5](STATUS.md) · [Skok w zerze](ALFA_XXXVII.md) · [Testy](check_alfa_xxxix_xliii.py)

**Twierdzenie XLI.1 · projekt dowodu do audytu.** Niech $f$ będzie dodatnią sumą w sensie [XXXIV.1](ALFA_XXXIV.md), z ustaloną skończoną liczbą $J$ niezerowych wag, $0<a_1<\cdots<a_J$, przy ustalonym niecałkowitym $k>0$. Oznaczmy

$$
k_c=1-2/\pi,\qquad c_*=1+\pi(k-1)/2.
$$

Symbol $c_*$ w tej notatce oznacza współczynnik z XXV, a nie wysokość podzieloną przez pierwiastek w XXXVI. Wtedy

$$
m_f(r)-2r\sim
\begin{cases}
\displaystyle\frac{2}{k}\frac{r}{\log r\,\log\log r},
 & J=1\ \text{lub}\ k\ge k_c,\\[6pt]
\displaystyle\frac{-2c_*}{k}\frac{r}{\log r},
 & J\ge2,\quad 0<k<k_c .
\end{cases}
\tag{41.1}
$$

Obie poprawki są dodatnie. Nowa treść dotyczy $k\le k_c$. W drugim wierszu w równaniu dokładniejszego progu należy użyć $B=\log(a_J/a_1)$. Przy $J>2$ znaczenie ma kolejność parametrów zaniku. Nie przechodzimy tu do granicy $J\to\infty$. W §5 podajemy konkretną przeszkodę dla takiego przedłużenia. Dowód wykorzystuje wcześniejsze projekty XX.2, XXIII, XXXIV i XXXVI–XXXVIII.

## 1. Rozdzielenie wszystkich składników na prawo od zera

Zostaje $0<k\le k_c$. Bierzemy $m=2q$, $\delta=p/q-1=-s$ w paśmie (36.1), $\theta\le\theta_c<1$, $P=\pi/2$. Jak w XXXVI, $a=\Re A=2(\varepsilon+s)+O(\varepsilon^2)$, $b=\Im A=2+O(\varepsilon^2)$. Przy $X_c=1-h_0$ wybieramy $Y_c=P-d_1 h_0$ z $P/2<d_1<1$ i dowolne stałe $R_c>Y_c$. Zachowujemy (36.5), w tym $Y_c/\sqrt{X_c}<P$, oraz interpolację w (36.6). Nie narzucamy warunku zbieżności nieskończonego szeregu.

Przy $h_0>0$ małym ustalonym i $|x-X_c|\le\varepsilon R_c$ dla każdego składnika mamy $\Re\zeta\ge c$, $|\zeta|\le1-c$, $\zeta=\theta+(1-\theta)x$. Na dysku zatem $|h_j|\le\exp(q^{1-\xi})$ dla pewnego stałego $\xi>0$. To samo wystarcza w (36.7), bo $q^{1-\xi}=o(q\varepsilon^D)$ dla każdego stałego $D$. W (36.6) rozdzielamy całą sumę na $J$ składników, z ich własnymi pochodnymi, tym samym $X_c$ oraz tym samym zaokrągleniem. Reszta od zera do $X_c$ z odjętymi pochodnymi pozostaje jedna. Stosuje się do niej [XXXVII](ALFA_XXXVII.md) w części dla sum skończonych. Wystarczają $k>0$, holomorficzność nad rozcięciem i osłona $\exp(q^{1-\xi})$ w §2 oraz $\exp(q^{o(1)})$ na krótkiej ujemnej części w §5. Fakt, że istnieje pierwsza niecałkowita potęga dla sumy skończonej, jest z [XXIX](ALFA_XXIX.md), jak w XXXIV §3.

Otrzymujemy zatem dokładnie skok (37.1) oraz błąd z §1 tamtej notatki dla reszty. Trzeba jeszcze sprawdzić osobno każdą transformatę od $X_c$ w prawo. W szczególności nie zakładamy teraz $\Re(wH'(z_0))>0$ w końcu.

## 2. Zastąpienie poziomego przejścia przez siodło

Dla $B_j=\log(a_j/a_1)$, $\nu_j=c/b_0+\deg P_j$, $\Delta_j=\nu_j-\nu_1$ stosujemy potencjał $V[B_j]$ i siodło $z_{B_j}$ z XVIII. Na $K$, krótkim pionie i w rurze dostatecznie małej szerokości $c_2\varepsilon$ zachodzi

$$
W[\mathcal L_{c,j}]=e^{\Delta_j L-qV[B_j]}
 \left(\frac{c_j}{c_1}
 \frac{e^{\nu_j z_{B_j}} H'(z_{B_j})}
 {\sqrt{w(H'(z_{B_j})-H''(z_{B_j}))}}+O_{\log}(q^{-1/5})\right).
\tag{41.2}
$$

Tu $c_j$ jest wiodącym współczynnikiem $P_j$. Potrzebujemy też wersji po normalizacji przez $D$ do stałej wysokości $V_*$, z wykładniczo małym błędem od pionu w $X_c$ i łącznika. Rozróżniamy te dwie osłony.

Po przejściu po pionie w $X_c$ zgodnie z (36.7) dołączamy odcinek prosty z $X_c+i\varepsilon Y_c$ do lewego końca drogi [XXXI (31.4)](ALFA_XXXI.md), teraz z $z_{B_j}$ zamiast $z_0$. Parametr po lewej to $S=h_*/\varepsilon$ z małym ustalonym $h_*>0$. Na rozważanych drogach $|\arg w|\le\pi/2+o(1)$ i $|w|$ jest ograniczone z góry i oddzielone od zera. W górnej połowie przy $l=\tan(\arg w/2)$

$$
x_-=1-(1-il)h_*+O(h_*^2+\varepsilon),\quad
|x_-|\le1-h_*/2,\quad
\Re(wx_-)\le\Re w-c h_* .
$$

Ostatnia nierówność wynika z $\Re(w(1-il))=|w|$. Na całym łączniku $\Re\zeta\ge c$, $|\zeta|\le1-c$ i otrzymujemy osłonę z §1. Koszt drugiego końca daje stałą stratę względem siodła. Koszt pierwszego końca po normalizacji jest $D+uX_c-v\varepsilon Y_c$ przy $w=u+iv$. Jest $\le-c\varepsilon$ na $K$ i pionach przez (36.2), (36.5) oraz dowód (36.7). Nierówność utrzymuje się dla przesunięć o $o(\varepsilon)$ w prawo lub lewo po tej samej stronie łuku przez ograniczone pochodne. W rurze przy $K$ z krótkimi wyjściami zastępujemy $D$ przez $-\Re(w+\varepsilon(wH(z_{B_j})-e^{z_{B_j}+B_j}))$ jak w XXXVI §4. Przy $u\to0$, $v\to2$ zmiana względem pierwszej wagi jest $O(\varepsilon |u|+\varepsilon^2)=o(\varepsilon)$, a przy $u$ oddzielonym od zera działa stały zapas. Wszystkie te błędy są więc wykładniczo małe.

Na drodze (31.4) ograniczony $l$ i $S/L\le k h_*$ pozwalają zastosować oszacowania z XXXI §2 z błędem $O(|s'|^2/L)$ w fazie $wH-e^{z+B_j}$ dla przyrostu $s'$ od siodła. Cały fragment do powrotu na oś ma $\Re(1+z/L)>0$, a $x(z)$ pozostaje w otoczeniu dodatniej półosi przez małe $h_*$. Nie wymagamy zbieżności szeregu w tym sektorze. Dla $z\ge0$ rzeczywistego wystarcza $H(z)\le C(1+z)^{D_2}$ dla pewnego stałego $D_2$, zamiast $H(z)\le z$ z XXXI. Zanik $e^{-q\varepsilon e^{z+B_j}}$ pochłania tę zmianę po zwiększeniu prawego końca. Rachunek Gaussa daje (41.2). Dla $v\ge V_*$ na pionie $u=a$ wybieramy małą stałą wysokość $\omega$ w $z$ i łącznik pionowy w $x$ jak na końcu XXXVI §4. Na łączniku $\Im x\gtrsim\varepsilon$, $|\zeta|\le1-c$, więc działa osłona §1. Na odcinku poziomym działa ta sama majoranta $C\varepsilon-c\varepsilon\sqrt v$ oraz (36.7) na pierwszym pionie. To zamyka ogony dla każdej wagi.

## 3. Jeden lub dwa rodzaje przeszkód

Macierzą odniesienia jest pierwsza transformata z §2 na $\Sigma$ z XXXVI. Dla $j\ge2$ piszemy $C_j=V[B_j]-V[0]$, $S_j=\varphi-C_j$. Przy górnym końcu stosujemy do każdej wagi osobno kartę siodła $w_{*,j}$, $U_j=\Re S_j(w_{*,j})$ z XVIII §1. Są to obliczenia lokalne na ustalonym otoczeniu $2i$ dla ustalonych $k>0,B_j>0$. Równanie w karcie ma pochodną oddzieloną od zera przy parametrach zerowych, niezależnie od znaku $k-1$.

**Drogi perturbacji.** Do $v=b+\varepsilon^{3/2}$ bierzemy dokładnie drogę $x_2(v)$ z [XX §1](ALFA_XX.md) z $B_j$ w miejscu $B$. Potem wracamy poziomo do pionu $a+iv$ i dalej w górę. Kierunek każdego siodła ma stałe małe $\kappa>0$. Wszystkie zmiany na wyjściu są $o(\varepsilon)$, więc (41.2) i osłona po normalizacji wystarczają. Odległość od $K$ wynosi co najmniej $c\varepsilon^6$. Można przeciąć wyjście odniesienia przez [XXIII (23.3)](ALFA_XXIII.md), bo potrzebna jest pierwsza kolumna. Deformujemy przed normalizacją, w $\Re w>0$ bez zmiany końców w nieskończoności.

Na części do obcięcia obowiązuje rachunek [XX §2](ALFA_XX.md). W szczególności przy $v-b=O(\varepsilon^2)$ mamy ubytek $c(v-\Im w_{*,j})^2/\varepsilon$, dalej poza okolicą końca na przesuniętym łuku wystarcza $c\varepsilon^3$ względem $U_j$. Do sprawdzenia powrotu zauważmy, że dla $\tau=v-b=\varepsilon^{3/2}$ na poziomym łączniku $\partial_u\Re S_j\gtrsim\sqrt{\tau}$ przez kartę końca ($\Re\varphi'\gtrsim\sqrt\tau$ i $C_j'=O(\varepsilon)$). Maksimum jest więc na pionie. Do dowolnej ustalonej wysokości na pionie

$$
\Re S_j\le U_j-c\varepsilon \tau^{3/2}
          +O_{V_*}(\varepsilon^2\tau+\varepsilon^4)
          \quad (\tau\ge\varepsilon^{3/2}).
\tag{41.3}
$$

Istotnie $\Re\varphi\le-c_{V_*}\varepsilon\tau^{3/2}$ przez XXIV §1, $C_j'=B_j\varepsilon+O_{V_*}(\varepsilon^2)$ i $U_j+\Re C_j(A)=O(\varepsilon^4)$. Oba błędy są mniejsze od straty, również na początku. To wystarcza do zaniku szybszego niż dowolna potęga $q^{-1}$ przy $q U_j\le C\log q$. Na odrzuconej części pionu pierwszej wagi działa sama $\Re\varphi$.

**Pojedyncza waga.** Gdy $J=1$, nie ma żadnej takiej perturbacji. W §2 zastąpiliśmy dokładnie brakujące oszacowanie XXXVI i uzyskaliśmy (37.1). Działa wtedy [XXXVIII §§1–4](ALFA_XXXVIII.md) z jednym dostosowaniem dokładności. W (37.5) błąd to $O_{\log}(q^{-k/2})$. W (38.6) można użyć $q^{-\alpha_0}$ z $\alpha_0=\min(1/12,k/4)$, a w (38.7) błędu $r^{-\alpha_0/2}$. Potęga ta nadal dominuje błąd znaku i jest mniejsza od przyrostu $X_f'-2$ w sensie rzędu. Dostajemy (38.1) oraz (38.8) dla pojedynczej wagi także tutaj.

**Punkt $k=k_c$.** Dla $j\ge2$, $d_\theta=(k-1)(1-\theta)$ mamy z rozwinięcia końca i $C_j$

$$
U_j=2B_j\varepsilon(\delta-\varepsilon(1+\pi d_\theta/2))+O(\varepsilon^3).
\tag{41.4}
$$

Gdy $k=k_c$, nawias jest $-s-\varepsilon\theta$. W paśmie (36.1) mamy $s\gg\varepsilon^2$, więc $U_j\le-c_j'\varepsilon s$. Wszystkie perturbacje poza skokiem są zaniedbywalne w wariacji przez §2, (41.3) i osłony siodła. Ponownie działa argument XXXVIII z podaną zmianą błędu. Dotyczy też wag o różnych stopniach, bo $e^{\Delta_j L}$ kosztuje najwyżej potęgę $q$.

## 4. Gdy $0<k<k_c$ i $J\ge2$

Teraz $c_*<0$. Rozważamy zakres $s\asymp e=e(q)=\varepsilon(q,0)$ przy $p=r$, z $m$ blisko progu zdefiniowanego poniżej. Dla $p\le r$ w paśmie (36.1) mamy już $s\ge c'e$. W (38.2) ujemny wyraz $-2s\log(1/s)$ dominuje nad $O(\varepsilon)$, więc cały skok ma wariację mniejszą od każdej odwrotnej potęgi $q$ przez (37.6) i (38.3). W tej części nie ma konkurencji między skokiem i siodłami.

Dla każdego $j\ge2$ z [XXV (25.5)](ALFA_XXV.md) przy $\theta=0$ otrzymujemy zera $U_j=0$ w zmiennej $\delta$

$$
\delta_j=c_*e+b_{k,B_j}e^2+O(e^3),\quad
b_{k,B}=(k-1)(\pi/2-2\log 2)-\frac{\pi k(k-1)}2(\log 2-B/2).
$$

Te wzory są rozwinięciami analitycznymi w lokalnych parametrach, bez użycia dodatniości $k-1$. Ich pochodna po $B$ dla współczynnika $b_{k,B}$ jest równa $\pi k(k-1)/4<0$. **Pierwszy próg przy wzroście $p/q$ ma ostatnia waga.** Przy $B=B_J$ definiujemy jak w XXV §2

$$
\mathcal H=qU_J+\Delta_J L-\tfrac12\log q-\tfrac32\log\varepsilon+\log|\mathcal Z_J|,
\quad \Theta=q\Im S_J(w_{*,J})+\arg\mathcal Z_J.
$$

W $\mathcal Z_J$ podstawiamy amplitudę z (41.2). Ujemny $c_J$ przesuwa fazę o $\pi$ i nie zmienia pochodnych. Wybieramy $p=r,\theta=0$ i $q_0$ z $\mathcal H=0$ w $|\delta-c_*e|\le |c_*|e/2$. Istnienie i jednoznaczność daje (41.4) na końcach oraz $\partial_q\mathcal H=-2Be+O(e^2)$ przy stałym $p$. Niech $X=2q_0$. Wtedy

$$
r/q_0-1=c_*e(q_0)+b_{k,B}e(q_0)^2+O(e(q_0)^3).
\tag{41.5}
$$

Dla $m=X+O(1)$ w $p=r,\theta=0$ wszystkie wcześniejsze $j\ge2$ mają $U_j\le-c\varepsilon^3$ przez rozdzielenie współczynników oraz $\partial_\delta U_j=2B_j e+O(e^2)$. Ta granica wystarcza w całym wymaganym obszarze. Rzeczywiście $\partial_p(qU_j)=2B_j\varepsilon+O(\varepsilon^2)$, a

$$
\partial_\theta(qU_j)=\frac{2B_j q\varepsilon}{1-\theta}
(\delta-2\varepsilon-\pi d_\theta\varepsilon/2)+O(q\varepsilon^3).
$$

Jak w XVIII §4 mamy $\delta/\varepsilon\le c_*(1-\theta)+O(\varepsilon)$, więc nawias podzielony przez $\varepsilon$ jest najwyżej $-1-\theta+O(\varepsilon)$. Ten argument działa na każdym ustalonym $[0,\theta_c]$ z $\theta_c<1$.

Zostają tylko dwa sprzężone okna ostatniej wagi. Przy $m=X+O(1)$ mamy $|Z|=\exp(\mathcal H)\le 2$. Z §3 i [XVIII §3](ALFA_XVIII.md) otrzymujemy (20.1) z $B=B_J$, ponieważ błędy poza oknami są mniejsze od każdej potęgi odwrotnej, a w oknach (41.2) ma dokładnie wymaganą amplitudę. Przy $\theta\ge1/2$ i granicy mniejszej od 1 wszystkie siodła mają ścisły zanik przez osłonę pochodnej. Gdy $\theta\to1$ działa drugi przypadek XXXIV §2 jak w XXXVIII §4, bo $s/\varepsilon\to0$ i $qs\to\infty$. Znak odniesienia jest zatem dodatni przez ciągłość od ogona i interpolację w (36.6). Rozmiary poza (36.1) od strony małych $p$ obsługuje (34.2).

Dla porządku, lokalizacja z (20.1) wymusza przy niedodatnim znaku $l=r-p=O(1)$, $y=q e(q)\theta=O(1)$ i $\Theta-\Omega=O(e)$ dla pewnej nieparzystej wielokrotności $\Omega$ liczby $\pi$. Wynika to z $|\mathcal H|=O(e)$ i powyższych osłon pochodnych. Na takich zbiorach ograniczonych, dla $a_0=m-X$, po podzieleniu ilorazu przez $(Be)^2$ mamy jak w (21.5)

$$
(a_0+2l+2y)^2+\left(\frac{\Theta-\Omega}{Be}\right)^2-1+O(e),
\quad \partial_y\Theta=-2B+O(e).
$$

Tutaj $\partial_p\Theta=O(e^2)$ i $\partial_q\Theta=-2Be+O(e^2)$ przy $\theta=0$ przez drugą linię (25.5). Dla $m=\lceil X+2\rceil$ dostajemy ścisły znak dodatni. Z drugiej strony wybieramy $y_0\in[\pi/B,2\pi/B]$ z $\Theta(q_0,r,0)-2By_0=\Omega$ i całkowite $m$ najbliższe $X-2y_0$. Dla tego $m$ przy $p=r$ możemy dobrać $y=y_0+O(e)>0$ z $\Theta=\Omega$ przez pochodną. Pierwszy kwadrat wynosi co najwyżej $1/4+O(e)$ i test jest ujemny. Stąd $m_f(r)=X+O(1)$. Równanie (41.5) kończy dowód (41.1).

## 5. Dlaczego pozostał problem szeregów przy $k<1/2$

Przy $\theta=0$ i stałym $0<X<1$ najwyższa dozwolona wysokość na pierwszym pasie $\Re e^{L+z}>0$ ma w skali $x=X+iY$ postać $Y\le\varepsilon(P X^{1-k}+o(1))$. Na pionie kontaktu $v=b l_X$ z (37.4) potrzebna jest przy $s=o(\varepsilon)$ wysokość co najmniej $\varepsilon(\arccos(1-X)+o(1))$ dla zaniku (37.3). Dla małych stałych $X$ ta druga wielkość jest większa, bo $\arccos(1-X)\sim\sqrt{2X}$.

Co więcej, samo przesunięcie kontaktu w prawo nie usuwa tej przeszkody. Dla $l=l_X$, $v=bl$ i $u\ge0$ graniczne $D(u+2il)+uX$ przy zerowych parametrach znika dla $u=0$ i ściśle rośnie dla $u>0$, bo

$$
\Re\sqrt{1+4/(u+2il)^2}>\sqrt{1-l^{-2}}=1-X.
$$

Wystarcza osłona części rzeczywistej liczby pod pierwiastkiem. Przy $u\to\infty$ dominuje $uX$ przez (36.3). Ewentualny lepszy punkt ma więc $u=o(1)$. Tam analityczność w parametrach na stałym otoczeniu $2il$ daje zmianę pochodnej względem granicznej $O(\varepsilon)$, czyli możliwą poprawę tylko $o(\varepsilon)$ względem $u=a$ (dla $u<a$ używamy też zerowania pochodnej granicznej w zerze). Z (36.2) na tym kontakcie ogólniej konieczne jest

$$
\frac{s}{\varepsilon}\ \ge\
\frac{l_X(\arccos(1-X)-P X^{1-k})}{1+A_3(l_X)-X}+o(1).
\tag{41.6}
$$

To dodatnie ograniczenie dla odpowiedniego stałego $X$ przy $k<1/2$. Dotyczy konkretnego oszacowania modułu na pierwszym pasie z kontaktem w prawej półpłaszczyźnie. Nie jest dolną granicą samego minimum. Dla pełnej theta pozostaje ustalić, czy przeszkoda daje rzeczywisty wkład z oscylacją, czy można ją usunąć przez przekształcenie sumy przed szacowaniem modułu.

## 6. Najsilniejsze ograniczenie z tych kontaktów i granica przy połowie

Można dokładniej określić koszt samej metody. Niech $\mathcal C(k)$ będzie supremum prawej strony (41.6) bez reszty po $0<X<1$. Wstawmy $1-X=\tanh v$. Wtedy $l_X=\cosh v$ i $1+A_3(l_X)-X=v$. Zatem

$$
\mathcal C(k)=\sup_{v>0}\frac{H(v)-P e^{-(1-k)v}\cosh^k v}{v},
\quad H(v)=2\cosh v\,\arctan(e^{-v}),\qquad P=\pi/2.
\tag{41.7}
$$

Jeśli droga ma działać dla każdego ustalonego $X$, to $\liminf s/\varepsilon\ge\mathcal C(k)$ bez potrzeby jednostajności reszty w $X$. Dla każdego $0<k<1/2$ mamy

$$
\mathcal C(k)>\max(0,-c_*).
\tag{41.8}
$$

Istotnie przy $v\downarrow0$ iloraz wynosi $-c_*+Pk(1-k)v/2+O(v^2)$, bo $H'=H\tanh v-1$, $H''(0)=P$. Przy $v\to\infty$ licznik dąży do 1. Stąd maksimum jest osiągnięte wewnątrz. Nawet przy $k<k_c$ sam próg ze skończonych sum nie wystarcza do tego oszacowania.

Dla $y_0=\pi/(2\sqrt2)$ z problemu Sry i jedynego dodatniego rozwiązania $y_0(1+x_*)e^{-x_*}=1$ zachodzi

$$
\lim_{k\uparrow1/2}\frac{\mathcal C(k)}{1-2k}=\frac1{1+x_*}.
\tag{41.9}
$$

Przy $k=1/2$ licznik w (41.7) jest ujemny dla każdego $v>0$. Równoważnie $\alpha<P\sqrt{1-\cos\alpha}$ dla $0<\alpha=\arccos(\tanh v)<P$, co wynika ze ścisłego wzrostu $\alpha/\sin(\alpha/2)$. Przy zerze sam iloraz ma ujemną granicę. Zatem punkty maksymalizujące uciekają do nieskończoności. Piszmy $\delta=1-2k$, $x=\delta v$. Przy $v\to\infty$ mamy $H=1+O(e^{-2v})$, a odjęty składnik to $P2^{-k}e^{-x}(1+O(e^{-2v}))$. Po podzieleniu ilorazu przez $\delta$ na każdym zwartym podprzedziale $x>0$ mamy jednostajną granicę $(1-y_0 e^{-x})/x$. Przy $x\to0$, $v\to\infty$ licznik jest ujemny, a przy $x\to\infty$ przeskalowany iloraz znika. Maksimum dodatnie jest więc w stałym zwartym przedziale $x>0$. Różniczkowanie daje (41.9) i jednoznaczność granicznego maksimum. Tutaj zmienia się $k$ dopiero po przejściu do granicy w (41.6). Stała $y_0$ jest ta sama co w etapie 72, lecz (41.9) opisuje ograniczenie metody przy zmiennym $k$, bez wniosku o $m_f$ w samym $k=1/2$.
