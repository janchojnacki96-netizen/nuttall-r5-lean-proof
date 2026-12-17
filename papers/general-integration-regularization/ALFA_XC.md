# Alfa XC · dwie części szeregu i kontur przy dodatnim brzegu

17 grudnia 2026 · [Punkt 2](STATUS.md#kolejnosc) · [Karta](ALFA_LXXXIX.md) · [Znak](ALFA_XCIII.md) · [Test potencjału](check_alfa_lxxxix_xc.py)

**Projekt lematu konturowego.** Zakładamy wcześniejsze argumenty XX.2, XXIII (w tym (23.3)), XXXVI–XXXVII, XLI §§1–3, XLIV §4 i LIII. Nie zakładamy (44.2) z jednostajnym zapasem. Niech $\theta\to0$, $C=kL(1-p/q)\to C_0>0$, $0<k<1/2$. Przyjmujemy XXXV oraz podział na grupy w kolejności z (78.1). Wystarczy, by przy $u_n\asymp\log q$ szerokości grup dążyły jednostajnie do zera. Grupy mogą zależeć od rzędu. Przy mniejszych $u_n$ zastosujemy podział z XCII. Pierwszą wagę zachowujemy osobno.

## 1. Rozdzielenie przed deformacją

Najpierw wybieramy $X_c=1-h_0,Y_c,R_c$ z XLI §1, **wyłącznie dla skończonego początku**. Również odcięcie wyjść macierzy odniesienia i dużą wysokość $V_*$ ustalamy niezależnie od dalszego podziału. Następnie wybieramy małe stałe $h_*>0$ i $\rho>0$, przy czym $\rho$ jest dostatecznie małe względem $h_0,h_*$ i $k$. Do części początkowej dołączamy całe grupy z $u_n\le\rho\log q$. Zakładamy, że każdy ich parametr spełnia $\log(a_j/a_1)\le 2\rho\log q$. Liczba wyrazów jest wielomianowa w $q$.

Na dysku przy $X_c$ i na początkowym wykresie XXXVII z $\Re x\le X_c$ mamy $|\theta+(1-\theta)x|^k\le1-c$ z $c>2\rho$ dla dużych $q$. Osłona XLI §1 dla tej sumy to $\exp(q^{1-\xi})$, $\xi>0$. Na krótkiej ujemnej części wystarcza $\exp(q^{2\rho+o(1)})$ w miejsce $\exp(q^{o(1)})$. W rzeczywistości na dodatnim brzegu możemy użyć **odcinka rzeczywistego od 0 do $X_m$** z XLIV §4 oraz pionu w $X_m$. Dalej bierzemy wykres $Y=c_*\sqrt X$ z (37.2) w skali $\Im x=\varepsilon Y$. Warunek $\alpha_X<Y$ wynika z (36.5) i wzrostu $\arccos(1-X)/\sqrt X$ (podstawienie $X=2\sin^2 z$). Zatem na całym wykresie działa (44.5)–(44.6). Nie używamy tu osłony skoku ani (35.2). Po interpolacji (36.6) pozostają transformaty od $X_c$ w prawo. Macierzą $M^\circ$ jest tylko pierwsza z nich na $\Sigma$ jak w XLI. W szczególności nie włączamy do niej transformaty całego szeregu w rurze przy $K$.

**Ogon** $u_n>\rho\log q$ traktujemy od 0 do nieskończoności bez $J_n$. Wybieramy $U_+<1$ tak blisko 1, by na prawo od niego $1-(\theta+(1-\theta)U)^k<\rho/3$. Przy $U_+$ od wysokości $\Im z=P-\delta$ do osi oraz dalej na osi z (35.3) otrzymujemy spadek $\exp(-q^{1+c})$ na każdym stałym odcinku. Istotnie $\Re e^{z+u_n}\ge c q^{\rho/2}$ i wykładnik zawiera $q\varepsilon$. Połowa spadku pochłania sumowanie po $a_j$. Na nieograniczonej osi pochłania także $e^{q(\Re w)x}$ na pierwotnej drodze przesuniętej z XXXVII §1, gdyż $x^k/\log(2+x)$ ma dodatnie minimum dla $x\ge U_+$. Dla całki po $w$ wystarczają ograniczoność części rzeczywistej i ogon (36.4) z $s\asymp1/\log q$.

Po lewej zachowujemy XLIV §4 do $U_-$ bliskiego 0, gdzie $S=(1-\theta)C$ jest oddzielone od 0 i (44.3) ma zapas. W środku stosujemy dokładnie rozszerzoną drogę LXXIX §2. Na prawym końcu nie używamy (44.3). Dla każdej wagi ogona mamy tam $\Re(z+u_n)\ge cL$, więc koniec leży wyłącznie na prawej części drogi, poniżej $P$ o co najmniej $\delta/2$, również na łączniku. Nie występują wagi z siodłem na prawo od $U_+$. Pozostają karty na zwartym podprzedziale $0<X<1$ oraz błąd $O(e^{-c q/L})$ w wariacji, o ile $q\Re F_{*,n}-D_n\le o(q/L)$ i stosujemy (78.5) lub jej wersję z XCI. Przy siodłach bliskich lewemu łącznikowi działa stały zapas, więc fragmenty obciętych kart można włączyć do błędu. Tak omijamy użycie (44.2) dla nieskończonej sumy na prawym końcu.

## 2. Skończony początek przy zmiennym $u$

Niech $u\ge u_{\min}>0$, $\sigma=u/L\le 2\rho$, $y=(1-(1-\sigma)^{1/k})/(1-\theta)$. W (89.1) identycznie
$$
 C_u'(w)=x_0(w)-x_u(w)=y+O(\varepsilon y),\qquad C_u(w)=y w+O(\varepsilon y).
\tag{90.1}
$$
Na stałym otoczeniu z XLI te rozwinięcia z pochodnymi wynikają z analityczności, ponieważ przy $1/L=0$ są dokładne i przy $\sigma=0$ obie strony znikają. Stałe można ustalić przed zmniejszeniem $\rho$.

Dla transformat z (36.6) używamy interpolowanego pionu w $X_c$ i drogi (31.4) z $z_u$ zamiast $z_0$. Odcięcie po lewej ma parametr $h_*/\varepsilon$. Po wyłączeniu $w H'(z_u)$ błąd kwadratowy w fazie $wH-e^{z+u}$ jest $O(|s'|^2/L)$ dla przyrostu $s'$ na tej drodze. Mamy $H'(z_u)=(1-\sigma)^{d/k}+O(1/L)$, główny czynnik jest rzeczywisty dodatni i oddzielony od 0. Oszacowania po załamaniu w XXXI §2 można stosować przy $|\arg w|\le P+c$ z małym stałym $c$, przez ciągłość na ograniczonym zakresie, ścisły spadek kwadratowy przy zerze i liniową osłonę po lewej. W rachunku dla $t'\le-4$ używa się $F\le t'+\cos\psi+e^{t'}$. Dalej po prawej wracamy do osi przy $\Re z=-u+O(1)+R_1$ i korzystamy z wykładnika $-q\varepsilon e^{\Re z+u}$. Dla przyrostów do $O(L)$ osłonę daje ograniczenie $H'$ na odcinku z $1+\Re z/L\ge1-3\rho$. Dalej wystarcza wielomianowa osłona z XLI.

Lewy koniec to $1-(1-i l)h_*+O(h_*^2+\rho+\varepsilon)$, $l=\tan(\arg w/2)$. Na połączeniu z $X_c+i\varepsilon Y_c$ mamy osłonę $\exp(q^{1-\xi})$ po dalszym zmniejszeniu $\rho$, jak w §1. Przy końcu od strony siodła jest stała strata w $\Re(wx)$, przy $X_c$ stosujemy (36.7) **na drodze o $\Re w\ge a$**. Na $K$ i przy przesunięciu w prawo działa ta sama osłona, gdyż przy końcu $\partial_{\Re w}(D+X_c\Re w)<-h_0/2$ i poza końcem $-h_0\Re w$ daje zapas. W §3 na drodze początkowej przesunięcie $\varepsilon^6$ w prawo na pionie zmienia (36.2) o $O(\varepsilon^6)$ na skończonych wysokościach, więc zachowuje zapas w (36.7). Przy dużych $v=\Im w\ge V_*$ na pionie $a+iv$ wystarcza dla wszystkich wag od $X_c$ w prawo droga z $\Im z=\omega$ z XLI §2. Przed przejściem na nią pion w $X_c$ zachowujemy do wysokości $\varepsilon Y_c$, następne połączenie ma $\Im x\gtrsim\varepsilon$. Na poziomie $\omega$ współczynnik $e^u\ge1$ wzmacnia ujemny wyraz, a $H'$ jest oddzielone od zera od $X_c$ w prawo. Obowiązuje osłona z końca XLI §2.

## 3. Wyjście ponad koniec bez przenoszenia błędu pionu

Piszemy $S_u=\varphi-C_u$, $U=\Re F_*$. Stosujemy drogę XX §1 z
$$
 D_*=\Re w_*-a+\kappa(\Im w_*-b)=y^2(\kappa+O(y^2+\varepsilon)).
$$
Poniżej $b$ bierzemy $\max(x_K+\varepsilon^6,a+D_*)$. Od $b$ do $b+R y^2$ bierzemy $a+D_*-\kappa(v-b)$ z dużym stałym $R$, potem wracamy poziomo na $a$ i zostajemy na pionie. Zmniejszamy $\rho$ po wyborze $R$. Na skośnej części zmienna $\Re w$ może być ujemna. Następujące rozdzielenie jest dlatego konieczne.

Na odcinku od $a+D_*+ib$ do $a+i(b+Ry^2)$ startujemy po drodze poziomo w lewo do $A+\varepsilon^6$, następnie pionowo do wysokości $b+Ry^2$ i poziomo do końca odcinka. Dla tej drogi rozdzielamy dokładną transformatę w stałym punkcie $x_\natural=1-h_*+i h_*$. Wkład do tego punktu, razem z interpolacją, zostaje na drodze początkowej z ubytkiem $c\varepsilon$ przez §2. **Tylko całkę od $x_\natural$ do nieskończoności** przenosimy na skośną część i powrót. Jest holomorficzna w $w$ i omijamy zero w $w^{-m}$. Punkt $x_\natural$ łączymy z początkiem (31.4). Na tym krótkim łączniku $\Re(wx)\le\Re w-c h_*$ oraz $D+\Re w=O(\varepsilon+ (R y^2)^{3/2})$ przez kartę końca. Zapewnia to stały spadek. Normalizację przez $G$ włączamy dopiero po zmianie drogi. Poniżej $b$ i na dalszym pionie wolno nadal korzystać z §2. To rozdzielenie usuwa potrzebę przedłużania (36.7) na lewo o $O(y^2)$.

## 4. Jednostajny spadek

Na skośnej części po podstawieniu $v=b+y^2 z$ zachodzi w $C^2[0,R]$
$$
 \frac{\Re S_u+\Re C_u(A)}{y^3}=
 -\frac23\Im(z+i\kappa(z-1))^{3/2}+\kappa(z-1)+O_R(y^2+\varepsilon).
\tag{90.2}
$$
To bezpośrednio (89.1), (90.1) i karta XVIII. Druga pochodna głównej funkcji jest ściśle ujemna jak w XX §2. Zatem ubytek od siodła wynosi co najmniej $c_R(v-\Im w_*)^2/y$. Ponadto
$$
 U+\Re C_u(A)=O(\varepsilon y^3).
$$
Różnica po wyłączeniu $y^3$ jest analityczna, a przy $1/L=0$ czysto urojone są oba działania przed wzięciem części rzeczywistej. Tego dodatkowego czynnika nie można zgubić. Na pionowej części poniżej $b$ mamy $\Im\varphi'\le-cy$ przy $|w-A|\asymp y^2$ i $\Im C_u'=O(\varepsilon y)$. Dalej na przesuniętym łuku przy końcu $\Re(C_u(w)-C_u(A))\ge c y D_*$ i $\Re\varphi=O(\varepsilon^6)$, poza nim jest strata $\gtrsim y$. Stosujemy tu $y\gtrsim\varepsilon$, więc $\varepsilon^6=o(y^3)$.

Na powrocie przy $\tau=v-b=R y^2$ mamy $\partial_{\Re w}\Re S_u\ge c\sqrt\tau$ z lokalnego pierwiastka i (90.1) po zwiększeniu $R$. Maksimum leży na pionie $a$. Dla $R y^2\le\tau\le V_*-b$ przez XXIV §1 i (90.1)
$$
 \Re S_u(a+iv)\le U-c\varepsilon\tau^{3/2}
                      +O(\varepsilon y\tau+\varepsilon y^3)
 \le U-c'\varepsilon\tau^{3/2}.
\tag{90.3}
$$
Ostatni wybór $R$ zależy od stałych na ustalonym pionie. Wszystkie odległości od $K$ są co najmniej $c\varepsilon^6$. Przy przecięciu wyjścia odniesienia potrzebujemy (23.3).

## 5. Co dokładnie daje ten rachunek

Na każdej drodze wzór (79.3) stosujemy z $t=z+u$, $z_{\rm amp}=q\varepsilon e^t$ i odpowiednią sumą $B_n$. Przy $|z_{\rm amp}|\le Kq$ potrzebna jest osłona $|B_n|\le \exp(-D_n+O(q^\alpha))$ z $\alpha<1$ i $qU-D_n\le o(q/L)$. Na częściach z ubytkiem rzędu $q/L$ wystarcza zamiast tego koszt $o(q/L)$. Po prawej dla dużego $\Re t$ oszacowujemy pierwotne wyrazy. Na bliższej części, gdy $qU-D_n$ może być dodatnie, porównujemy ubytek **względem** $qU-D_n$. Poza oboma otoczeniami o promieniu $q^{-a_0}$ w zmiennych $w$ i $z-z_u(w)$, $0<a_0<1/2$, w wykładniku uzyskujemy ubytek przynajmniej $c q^{1-2a_0}/L$ albo bezwzględny $cq/L$. Parametr $a_0$ wybieramy stosownie do kosztu amplitudy.

Gdy w oknach Gaussa amplituda ma małą zmianę względną i jej wzrost dalej jest pochłaniany przez oba spadki, całkowanie najpierw po $z$, następnie po $w$ daje
$$
 Z_n=\frac{e^{qF_*}}{\sqrt q}\,
 \frac{(1+i\kappa)\,H'(z_u(w_*))\,K_*(w_*,w_*)}
 {\sqrt{2\pi(1+i\kappa)^2 S_u''(w_*)}\sqrt{w_*(H'-H'')}}
 \frac{e^{(c/b_0)(t_*-u)}}{c_1e^{n_1L}}\,B_n(q\varepsilon e^{t_*}).
\tag{90.4}
$$
Tutaj $Z_n$ jest masą górną pomnożoną przez jądro diagonalne, $t_*=z_u(w_*)+u$. Pierwszy pierwiastek ma dodatnią część rzeczywistą, drugi jest z (41.2). Kierunek w $w$ to $i(1+i\kappa)$, stąd dzielnik $2\pi i$ w mierze daje czynnik $(1+i\kappa)/(2\pi)$. Mamy $S_u''\asymp 1/y$ co do modułu i $|K_*(w_*,w_*)|\asymp y^{-2}$ z XVIII. Na oknach $q^{-1/2}\log^2 q$ reszta sześcienna po obu rozwinięciach to $O_{\log}(q^{-1/2})$, gdyż wszystkie pochodne kosztują najwyżej potęgę $1/y=O(\log q)$. Stosunek wariacji do modułu masy jest ograniczony przez stałą z obu gaussowskich spadków i ustalonego kąta. Dokładność względna zależy jeszcze od amplitudy i jest sprawdzana w XCIII. Przy obliczaniu fazy nie różniczkujemy błędów.

**Kontrola numeryczna.** Skrypt rozwiązuje równania końców przez całkowanie na obwodzie. Obraz elipsy Żukowskiego $z=(t+1/t)/2$ dla $|t|=1.35$ ma postać $w=a+b(iz+0.45(1-z^2))$. W średniej z XVIII §1 jakobian po skróceniu pierwiastka to $(1+0.90iz)/\sqrt{1+0.90iz+0.45^2(1-z^2)}$. Skrypt porównuje 256 i 512 punktów, oblicza pierwiastek (89.1), całkuje fazę w karcie i kontroluje spadki na skończonych próbkach. Nie jest to weryfikacja przedziałowa całej drogi.

**Do osobnej kontroli.** Najważniejsze przejścia to rozdzielenie przy $x_\natural$, (90.3), gałęzie pierwiastków w (90.4) i użycie wspólnego jądra XXIII dla obu części szeregu. Lemat daje rozkład całek, sam nie dowodzi znaku.
