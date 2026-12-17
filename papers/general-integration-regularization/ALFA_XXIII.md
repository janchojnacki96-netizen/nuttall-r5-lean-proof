# Alfa XXIII · oba końce łuku i jednostajna osłona operatora

16 grudnia 2026 · [G07](STATUS.md) · [Lemat XX.2](ALFA_XX.md) · [Oszacowania skalarne](ALFA_XXIV.md) · [Kontrole](check_alfa_xxiii_xxvi.py)

**Wniosek audytu wewnętrznego.** Sprawdzamy dwa konkretne zastosowania XX.2. Znak w (20.1) zostaje bez zmiany. Przy odbiciu półwykładnika pojawia się $(-1)^p$, który znika w skokach i w znormalizowanej macierzy. Dla niżej wybranych brzegów soczewki norma operatora Cauchy'ego pozostaje ograniczona przez stałą także przy $\chi\to0$. Wykorzystując pierwszą kolumnę można kontrolować jądro wzdłuż całych wyjść poza otoczeniem $K$, łącznie z końcami obcięcia.

To drugi argument w obrębie projektu. Wykorzystuje te same równania skalarne i klasyczne wzory Airy'ego. Nie jest niezależną recenzją całości.

## 1. Które założenia są używane

Zachowujemy $F=f_q e^{-qV_1}$, $G$, $T$, $K$, $N$, $J_f$, $U$, $L$, $\varphi$, $\ell$ i orientację od dołu do góry z XX §3. Dwa warunki jednostajności zapisujemy jawnie.

1. Na środkowej części $K$ oba przedłużenia $\varphi$ mają ograniczone pochodne do drugiego rzędu w stałych jednostronnych otoczeniach. Pochodna normalna skierowana od łuku jest tam co najmniej $c>0$. Łuk ma ograniczoną krzywiznę i stosunek długości podłuku do cięciwy. Karty końcowe są analityczne na stałych dyskach, z jednostajnymi osłonami do trzeciej pochodnej dla kart i odwrotności oraz dolną granicą modułu pierwszej pochodnej.
2. Przedłużenia $V_1,f_q$ są analityczne przez drogę, w szczególności przez miejsca połączenia z wyjściami. W rurze szerokości $h$ przy $K$ mamy $|f_q-f_0|\le\eta_q=o(h)$, $f_0$ i jego odwrotność są jednostajnie ograniczone w stałym otoczeniu. Na pozostałych odcinkach wystarcza jednostajna osłona $f_q$. Można zmniejszyć $h,\chi$ do liczb $\le1$.

W obu zastosowaniach pierwszy punkt wynika z $\varphi'=TM$ i całek po stałym obwodzie w XIX §2 i XXI §2. W środku łuku znika pochodna styczna części rzeczywistej fazy. Jej pochodna pozioma na prawym brzegu jest oddzielona od zera przez przejście od wykresu granicznego na zwartej części. Równanie uwikłane daje ograniczone nachylenie i krzywiznę. Na końcach po wyłączeniu pierwiastka współczynnik jest analityczny i oddzielony od zera. W XXI stosujemy to wzdłuż wybranego podciągu z $\lim p/q>0$. Drugi punkt wynika z (20.2) albo (21.4) oraz holomorficzności transformat poza zerem. Sam znak pochodnej w punktach łuku bez kontroli jej zmiany w otoczeniu nie uzasadniałby przejścia na brzeg soczewki.

## 2. Dolny koniec i znak jądra

Ustalamy $G$ przy dodatniej nieskończoności tak, że jest rzeczywiste na prawym fragmencie osi rzeczywistej. Wartości przy końcach kontynuujemy po prawym brzegu. Z XIX §2

$$
\ell=2G(A)-V_1(A),\quad
\bar\ell=2G(\bar A)-V_1(\bar A),\qquad
\ell-\bar\ell=2\pi i\lambda,\qquad q\lambda=p .
$$

Istotnie całka z $G'$ wzdłuż dodatniego obwodu to $2\pi i\lambda$, a po ściągnięciu obwodu jest całką z $2G'_--V_1'$ po prawym brzegu w górę. Dla $\varphi_b=2G-\bar\ell-V_1$ mamy w dolnej karcie $\varphi_b(w)=\overline{\varphi(\bar w)}$ na odpowiadających gałęziach. W szczególności

$$
e^{q\varphi_b}=e^{q\varphi},\qquad
e^{-q\varphi_b\sigma_3/2}=(-1)^p e^{-q\varphi\sigma_3/2}.
$$

Wybieramy kartę dolną przez sprzężenie górnej, z fazą **zerującą się lokalnie**. Nie wstawiamy do potęgi $2/3$ fazy przesuniętej o okres. Gdy $w$ porusza się po odbitej drodze w kierunku odwróconym względem odbicia, lewa strona przechodzi w lewą. Zatem dla $P_b(w)=\overline{P_A(\bar w)}$ zachodzi $P_{b,+}=P_{b,-}\overline{J(\bar w)}$. Odwrócenie skoku w tym wzorze dałoby zły znak.

Mamy $T(\bar w)=\overline{T(w)}$, $g(\bar w)=-\overline{g(w)}$ przez normalizację w nieskończoności, $D_q(\bar w)=\overline{D_q(w)}$ przez zmianę kierunku całki i sprzężenie $1/i$. Stąd $N(\bar w)=\overline{N(w)}$. W znormalizowanej macierzy

$$
e^{-q\ell\sigma_3/2}Y(w)e^{-q(G(w)-\ell/2)\sigma_3}
$$

zmiana $\ell$ na $\bar\ell$ mnoży każdy z dwóch skrajnych czynników przez $(-1)^p$, więc ich iloczyn znaków to 1. Również iloraz $P_bN^{-1}$ jest sprzężeniem górnego ilorazu. Dla pierwszej kolumny modelu wyznacznik dwóch wartości po usunięciu lewego czynnika o wyznaczniku 1 wynosi $i\sinh(g(z)-g(w))/(D_q(w)D_q(z))$. Na przekątnej po podzieleniu przez $z-w$ dostajemy $ig'(w)/D_q(w)^2$. Nie pojawia się znak zależny od parzystości.

**Kontrola skoków bez wybierania strony z rysunku.** Niech $A_1,\ldots,A_4$ oznaczają cztery macierze z tabeli Airy'ego w XX w kolejności wierszy. Mamy
$A_1=A_4U(1)$, $A_1=A_2L(1)$, $A_2=A_3J_1$, $A_3=A_4L(1)$.
Wynika to z $Y_0+Y_1+Y_2=0$. Na ujemnej osi karty $J_f f^{\sigma_3/2}=f^{\sigma_3/2}J_1$ i $B_A J_1 B_A^{-1}=\operatorname{diag}(-i,i)$. Skok czwartej potęgi w $E_A$ znosi się, a wzrost $O_q(|w-A|^{-1/2})$ wyklucza biegun funkcji jednowartościowej. W drugim końcu stosujemy sprzężenie **całej** macierzy. Każda z obróconych funkcji Airy'ego użytych na sektorze ma argument w $[-2\pi/3,2\pi/3]$, wobec czego (20.4) opiera się na rozwinięciach jednostajnych. Przeniesienie właściwego wyjścia względem promienia dodatniego dotyczy tylko klina zaniku. Jego brzeg nie jest dodatkowym łukiem konturu błędu.

Źródła klasycznych wzorów to NIST DLMF [9.2.12](https://dlmf.nist.gov/9.2.E12), [9.7.5](https://dlmf.nist.gov/9.7.E5) i [9.7.6](https://dlmf.nist.gov/9.7.E6).

## 3. Jednostajna norma przy dwóch zbliżających się brzegach

**Lemat XXIII.1.** Dla poniższego wyboru soczewki na konturze błędu $\mathcal E_\rho$ mamy

$$
\|\mathcal C_{\pm}\|_{L^2(|dw|)\to L^2(|dw|)}\le C \tag{23.1}
$$

z $C$ niezależnym od małego $\rho$, $q$ i malejącego zapasu kątowego $\chi$, przy $\rho=o(\chi)$ i $\rho=o(h)$. Używamy normy po długości łuku na sumie odcinków. Węzły mają miarę zero.

**Konstrukcja.** W karcie $L_A$ i jej odbiciu bierzemy zamiast okręgu fizycznego przeciwobraz $|L_A|=\rho$. Jest to dozwolone w (20.4), bo odległość od końca na tym brzegu jest porównywalna z $\rho$. Po wyjściu po promieniach $\pm2\pi/3$ prowadzimy brzegi w karcie po

$$
-x\pm i\sqrt3\,\rho/2,\qquad x\ge\rho/2
$$

do stałej małej odległości od końca. Na tej części $\Re\varphi\ge c\rho\sqrt{x+\rho}$ z wzoru na potęgę $3/2$. Odwrotna karta $\Psi$ daje $\Psi(-x\pm i\sqrt3\,\rho/2)=\Psi(-x)\pm i\Psi'(-x)\sqrt3\,\rho/2+O(\rho^2)$ z osłonami pochodnych. Przesunięcie styczne ma rząd $O(\rho^2)$, więc rzut na łuk jest regularny od pewnego miejsca także przy $x=\rho/2$. W parametrze długości $s$ łuku $\gamma$ obie części zewnętrzne soczewki można zapisać

$$
\gamma_j(s)=\gamma(s)+i\gamma'(s)d_j(s),
\quad d_1\ge c\rho,\quad d_2\le-c\rho,\quad
|d_j|+|d'_j|+|d''_j|\le C\rho .
$$

Numery oznaczają strony, dziedziny mogą mieć różne końce. Na stałym środkowym fragmencie interpolujemy gładko od tych dodatnich odległości co do modułu do $\rho$ po każdej stronie. Jednostajne osłony kart dają potrzebne pochodne, a pierwszy warunek z §1 daje tam $\Re\varphi\ge c\rho$. Na konturze błędu pozostają tylko te dwa brzegi poza dyskami, dwa wyjścia poza dyskami i dwie zamknięte krzywe graniczne. Na $K$ oraz wewnątrz dysków skok błędu jest identycznością.

**Bloki na tej samej krzywej.** Na pojedynczym wykresie parametryzowanym długością lub przez $s$ odejmujemy od $\gamma'_j(t)/(\gamma_j(t)-\gamma_j(s))$ jądro $1/(t-s)$. Różnica jest ograniczona przez rozwinięcie do drugiego rzędu i dolną granicę długości cięciwy. Część główna ma jednostajną normę przez przedłużenie zerem do prostej i mnożnik Fouriera transformaty Hilberta. Dla wyjść wystarcza sama prosta. Na każdej krzywej zamkniętej przeskalowujemy przez $\rho^{-1}$ i dzielimy ją na stałą liczbę krótkich łuków. Po przeskalowaniu mamy te same osłony. Krawędzie sąsiednie w miejscu podziału obsługuje podana niżej nierówność dla $1/(s+t)$.

**Dwa przeciwległe brzegi.** Nie wolno tu po prostu oszacować modułu przez $C/(|t-s|+\rho)$ i twierdzić, że całka z tej majoranty jest ograniczona jednostajnie. Dla punktu źródłowego na brzegu $j$ i docelowego na $i\ne j$ piszemy $u=t-s$, $\Delta=d_j(s)-d_i(s)$. W razie potrzeby przedłużamy $d_j$ do końca drugiego przedziału w tej samej karcie. Mamy

$$
\frac{\gamma_j(t)-\gamma_i(s)}{\gamma'(s)}
 =u+i\Delta+O(u^2+\rho |u|),\qquad
\frac{\gamma'_j(t)}{\gamma'(s)}=1+O(|u|+\rho).
$$

W szczególności moduł mianownika jest co najmniej $c(|u|+\rho)$ dla małego $|u|$, a dalej stosujemy dolną granicę na cięciwę i $O(\rho)$ zmiany. Znak $\sigma=\operatorname{sgn}\Delta$ jest stały. Odejmując najpierw $1/(u+i\Delta)$, potem $1/(u+i\sigma\rho)$, dostajemy

$$
\left|\frac{\gamma'_j(t)}{\gamma_j(t)-\gamma_i(s)}
             -\frac1{t-s+i\sigma\rho}\right|
 \le C\left(1+\frac{\rho}{(|t-s|+\rho)^2}\right). \tag{23.2}
$$

Prawa strona ma ograniczone całki w obu kierunkach, więc wystarcza test Schura. Odjęte jądro ma normę najwyżej $2\pi$ na prostej bez czynnika $1/(2\pi i)$. Na przykład $1/(u+i\rho)=-i\int_0^\infty e^{-\rho v}e^{iuv}\,dv$, więc twierdzenie Plancherela daje tę granicę. Zmiana znaku i ograniczenie do przedziałów jej nie zwiększają. Elementy długości są jednostajnie porównywalne z $ds$. Ta część dowodu usuwa zależność od szerokości soczewki.

**Pozostałe pary.** Wspólny koniec przed obcięciem ma w karcie kierunki rozdzielone o kąt co najmniej stały dodatni. Wyjście jest w sektorze do $\pi/3$ w module, a zewnętrzne części brzegów mają argument o module co najmniej $2\pi/3$. Wyjście w małej stałej karcie może odchylić się od kąta początkowego o $O(|L_A|)$, co zostawia stałe rozdzielenie także przy $\chi\to0$. Dla pary wyjście–brzeg odległość jest więc co najmniej $c(s+t)$ przy odległościach $s,t$ od końca w karcie. Ograniczoność wynika z

$$
\int_0^\infty \frac{t^{-1/2}}{s+t}\,dt=\pi s^{-1/2}
$$

i testu Schura. W parze z okręgiem część do promienia $3\rho$ rozpatrujemy w skali $\rho$. Kąty przecięcia z okręgiem są jednostajnie poprzeczne, na brzegach poziomych składowa promieniowa w punkcie przecięcia ma moduł $1/2$, a na wyjściu $1+O(\rho)$ przy parametryzacji długością w karcie. Po podziale w węźle działa ponownie $1/(s+t)$. Na pozostałej części aż do stałego promienia całka z kwadratu modułu jądra na iloczynie krzywych jest najwyżej $C\rho\int_{3\rho}^\infty t^{-2}dt=O(1)$. Pozostałe rozdzielone fragmenty mają ograniczone długości i dodatnie odstępy. Możemy wykonywać wszystkie podziały na stałą liczbę części.

To dowodzi osłony całki głównej. Dla wartości brzegowych dochodzi tylko $\pm I/2$ z reguły Sokhotskiego–Plemelja na wnętrzach gładkich łuków. Dla gęstości gładkiej o nośniku poza węzłami reguła wynika z odjęcia wartości w punkcie i całki po małym półokręgu. Przedłużenie na $L^2$ wynika z otrzymanej normy i gęstości takich funkcji. Dla porównania ogólna teoria wartości brzegowych znajduje się u [Lenellsa, tw. 4.2](https://arxiv.org/abs/1401.2506). Jednostajność w $\rho$ wyprowadziliśmy bez założenia, że stała z twierdzenia dla pojedynczej krzywej jest wspólna dla całej rodziny.

## 4. Pierwsza kolumna aż do wyjścia

**Lemat XXIII.2.** Niech $0<d\le1$, $\rho=o(d)$ i

$$
E_q=\frac1{q\rho^2}+\rho^{-1/2}\exp(-c q\chi\rho^{3/2}),\qquad
\eta_q/h+ E_q/d=o(1).
$$

W obu zastosowaniach XX.2 dla $\operatorname{dist}(w,K),\operatorname{dist}(z,K)\ge d$ zachodzi

$$
|K_q(w,z)-K_*(w,z)|
 \le C d^{-3/2}\left(\frac{\eta_q}{h}+\frac{E_q}{d}\right). \tag{23.3}
$$

Każda ustalona pochodna łącznego rzędu $j$ kosztuje dodatkowo co najwyżej $C_j d^{-j}$. Tu odległość dotyczy **tylko głównego łuku**. Argumenty mogą leżeć na wyjściach i ich końcach.

**Dowód.** Dla $R$ z XX §3 skok błędu $I+\mathcal E$ spełnia $\|\mathcal E\|_\infty+\|\mathcal E\|_2=O(E_q)$ z (20.4) i konstrukcji z §3, po ewentualnym zmniejszeniu $c$. Przy ustalonym $q$ wewnętrzne węzły nie powodują dodatkowych residuów. W pierwotnej całce z analitycznej gęstości można lokalnie odjąć jej wartość w zmiennym punkcie. Całkę ze stałej po dwóch kolejnych fragmentach drogi dają logarytmy z przeciwnymi wyrazami w punkcie połączenia. Pozostaje ograniczona różnica wartości sektorowych. W końcu obcięcia zostaje tylko logarytm, a przy końcach $K$ obie macierze lokalne i odwrotności są ograniczone dla ustalonego $q$. Na węzłach okręgów wszystkie mnożniki mają skończone granice sektorowe. Małe okręgi pomocnicze dają więc wkład dążący do zera. Cauchy w każdej składowej i sumowanie dają

$$
R-R_\infty=\mathcal C(R_-\mathcal E),\qquad
R_--R_\infty=\mathcal C_-(R_-\mathcal E).
$$

Z (23.1) norma operatora po prawej jest $O(E_q)<1/2$ dla dużego $q$. Dla wiersza jednorodnego $R_\infty=0$ dostajemy zero, co przeczy istnieniu wielomianu z jądra. To daje odwracalność. Dla $R_\infty=I$ otrzymujemy $\|R_--I\|_2\le C E_q$ i $\|R_-\mathcal E\|_1\le C E_q$ przez skończoną długość. Konstrukcja $Y$ wymaga tylko odwracalności macierzy rozmiaru $p$. Znak $-1$ w ostatnim momencie $S_0$ z XX odpowiada współczynnikowi $-1/w$ w $1/(s-w)$.

Niech $n=N e_1$ będzie pierwszą kolumną modelu z **dokładną** amplitudą $f_q$, a $n_Y$ pierwszą kolumną znormalizowanej macierzy. Poza soczewką i dyskami

$$
n_Y(w)-n(w)=\int_{\mathcal E_\rho}
 R_-(s)\mathcal E(s)\frac{n(w)}{s-w}\frac{ds}{2\pi i}.
$$

Na wyjściach $\mathcal E=N(U(f_q e^{q\varphi})-I)N^{-1}$, zatem $\mathcal E(s)n(s)=0$ **dokładnie**. Jeżeli $|s-w|<d/2$, tylko wyjście może wystąpić pod całką, bo brzegi soczewki i okręgi leżą do $C\rho$ od $K$. W tej części zastępujemy $n(w)$ przez $n(w)-n(s)$. W całym dysku $|n|\le C d^{-1/4}$, a po zmniejszeniu promienia $|n'|\le C d^{-5/4}$, z modelu i wzoru Cauchy'ego. Te osłony obowiązują na odcinku do $s$ przez zastosowanie Cauchy'ego w dyskach promienia $d/4$ wokół jego punktów. W dalszej części wystarczy $1/|s-w|\le2/d$. Otrzymujemy

$$
|n_Y(w)-n(w)|\le C E_q d^{-5/4}.
$$

Z analityczności kolumny wielomianowej pomnożonej przez wykładnik $G$ poza $K$ osłona przechodzi przez wyjścia, również przez punkt obcięcia. Nie szacujemy drugiej kolumny w tym punkcie.

Przejście z $f_q$ na $f_0$ kosztuje $C d^{-1/4}\eta_q/h$ przez odjęcie wartości logarytmu w XX §3. W obu przypadkach stała macierz po lewej ma wyznacznik jeden. W ilorazie z dwóch kolumn koszt dla $|w-z|\ge d/4$ jest więc ograniczony przez prawą stronę (23.3). Dla $|w-z|<d/4$ odejmujemy od drugiej kolumny jej wartość w pierwszym punkcie i stosujemy osłonę pochodnej po zmniejszeniu $d$ o stały czynnik. W obu argumentach używamy tej samej analitycznej kolumny poza $K$. Okres $qG$ jest całkowitą wielokrotnością $2\pi i$. Usuwalność na przekątnej daje też osłony pochodnych w dwóch zmiennych.

## 5. Jeden wybór skal dla obu przypadków

Piszmy $H=\log q$. Bierzemy $d=H^{-8}$ i $\rho=H^{-10}$. W (20.2) mamy stałe $h,\chi$ i $\eta_q=O(q^{-1/5}H^{1/5})$ z okna $(q\varepsilon)^{-2/5}$. W (21.4) $h,\chi\ge c a\ge c'/H$, $a\ge c\varepsilon$ i $\varepsilon\le E$. Koszt przejścia od modułu Gaussa do całki jego modułu to $O(a^{-1/2})$. Błąd w (21.4) jest więc najwyżej

$$
C a^{-1/2}\big(\varepsilon q^{-1/5}+q^{-2/5}+(q\varepsilon)^{-1}\big)
  +O(q^{-1})=O(q^{-1/5}).
$$

W obu przypadkach $E_q=O(H^{20}/q)$, bo $q\chi\rho^{3/2}\ge c q/H^{16}$. W (23.3) otrzymujemy

$$
|K_q-K_*|\le C\big(q^{-1/5}H^{13}+q^{-1}H^{40}\big),\qquad |K_q|\le C H^{12}.
$$

W XX §4 przesunięcia $\varepsilon^6,\varepsilon^5$ przewyższają $d$ dla dużego $q$, a dyski wokół siodeł o promieniu $\varepsilon^9$ pozostają daleko od $K$ w skali $d$. W XXI §4 dalszy pion zaczyna się w stałej odległości od $K$. W obu zastosowaniach (23.3) obowiązuje więc na potrzebnych parach, w tym przy styku z odcinkiem $B_1$.

**Co sprawdzono.** Wniosek macierzowy XX.2 w obu zastosowaniach wynika z podanych danych skalarnych bez osobnej hipotezy o normie Cauchy'ego i bez omijania punktu obcięcia. Audyt osłon transformat i wyboru wysokości przeprowadzamy oddzielnie w [XXIV](ALFA_XXIV.md).
