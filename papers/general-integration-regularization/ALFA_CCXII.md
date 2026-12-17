# Alfa CCXII · obie osłony po odjęciu kosztu

17 grudnia 2026 · [B2–B4](PLAN_ABC_PO_CXCVIII.md) · [Wybór](ALFA_CCXI.md) · [Kontrola](check_alfa_ccxiii.py)

**Projekt twierdzenia.** Przy danych CCXI i wejściach analitycznych CXCII, w tym XX.2, XXIII, LIII, CI i osłonach konturów CLXIV, CLXVI, CLXXII–CLXXIV, otrzymujemy następujące dwa wzory. Pozostają zależne od A1 i B1. Przy ograniczonej $\lambda_r$ wymagamy warunku czasów regularnych CCXI §2 dla każdego podciągu z granicą zbiorów par. Przy rosnącej skali zakładamy $A_r=O(1)$ z (211.2).
$$
 \begin{aligned}
 E_r&=\max(M_d,J+S_r/W^2)+o(W^{-2}) &&(\lambda_r=O(1)),\\
 E_r&=\max(M_d,1/(U+A_r/2))+o(U^{-2}) &&(\lambda_r\to\infty).
 \end{aligned}\tag{212.1}
$$
Oba błędy są $o(H_r^2)$ przy $H_r=\max(M,J)$ jak w CXCII, bo w pierwszym przypadku $J\sim1/W$, a w drugim $M\gtrsim 1/U$. Dla drugiego stwierdzenia wybieramy grupę z ograniczonym $\delta_i-\log\ell_i$, więc $\ell_i$ jest oddalone od 0, $v_{u_i/T}=U+O(1)$ i $TD_i/r=O(1/U)$. Stosujemy (77.3).

## 1. Od stałej grupy do drogi całkowania

Przed zmianą $p,q$ zatrzymujemy całe grupy do $dT$. Dla nich używamy CXIX §1 i osłon kart §2 z rzeczywistymi kosztami. Usuwane grupy z $u_i<T$ dzielimy w odstępach $\ge1/r$ jak w XCI, do końca każdej grupy również jeśli przekracza $T$. Podział zachowuje granice grup przez (99.1). W grupie o $u_i/T\to1$ mamy szerokość $\le r^{-\alpha+o(1)}$, z $\alpha$ z (99.1). W obu skalach rozdrobnienie zmienia $\ell_i$ o $o(1)$, jednostajnie, bo pochodna po $u$ kosztuje co najwyżej potęgę $T$. Minimum kosztów części jest $D_i+O(r^{o(1)})$ przez (91.3). Zatem w granicznej obwiedni można używać starych par. Nowe punkty z większym kosztem przy tej samej pozycji jej nie zmieniają.

Niech $A$ oznacza podstawę jednej części, $D'$ jej koszt, $B'$ jej sumę po wyłączeniu $e^{-AY}$. Dla $|AY|\le rT^4$ mamy
$$
 |e^{-AY} B'(AY)|\le \exp(-\Re(AY)-D'+r^{o(1)}).\tag{212.2}
$$
W (91.1) szerokość względna $r^{-1+o(1)}$ razy $rT^4$ nadal wynosi $r^{o(1)}$, liczność daje koszt takiego samego typu. Przy większym iloczynie na osi działa CLVI §3 na sumach pierwotnych. Grupy zaczynające się przy $u_i\ge T$ można też zostawić bez kosztu. Na osi przy małym iloczynie $A_iY\ge r$ pochłania $o(r)$ z poniższych optymalnych dróg, a daleko działa CLVI. Dla dróg zespolonych szczegóły są w §4. Rozdzielanie dróg następuje w samych momentach jak w CLVI §1.

## 2. Górna granica

W pierwszej linii (212.1) wybieramy po zaokrągleniu w górę
$$
 q=r+\frac{r}{kT}\max(M_d+W^{-3},J+(S_r+\eta)/W^2)
$$
z ustalonym małym $\eta>0$. Dla $p\le r$ w pasie (36.1) każda część o $\ell$ oddzielonym od zera ma własny pion CLXIII. Przy małym iloczynie $X\le\ell+o(1)$ dla $x=b^2X$ i (212.2) daje w skali $rb$ osłonę $2\Psi(\ell)-2S_r-2\eta-D'/(rb)+o(1)$ z góry. Dla bardzo małego $\ell$ stosujemy jeden pion wybrany dla stałego małego $\epsilon$ zamiast $\ell$, z $\Psi(\epsilon)<-1$. Zachowujemy całkowalną stratę na pionie kosztem co najwyżej połowy zapasu jak w CLXIII §2. W każdym porównaniu z podniesionym $q$ stosujemy najpierw osłonę przy poziomie wyznaczonym przez samą drugą gałąź maksimum, bo $s=1-p/q$ może tylko wzrosnąć przy $|w|>1$. Różnica normalizacji $q/r=1+O(1/T)$ w ograniczonej wysokości przed odjęciem kosztu jest zaniedbywalna, niezależnie od rozmiaru $D'$.

W drugiej linii wybieramy analogicznie
$$
 q=r+\frac{r}{kT}\max(M_d+U^{-3},1/(U+A_r/2-\eta)).
$$
Z CLXXII §3 bierzemy parametr pionu $1/\ell$ zamiast 1, przy $\ell$ oddzielonym od zera. Z (172.2), $X\le\ell+o(1)$ i (212.2) górna osłona po podzieleniu przez $L_r$ to
$$
 A_r-2\eta+\log\ell-D'/L_r+o(1)\le -2\eta+o(1).
$$
Dla $\ell$ małych bierzemy $\epsilon$ z $\sup A_r+\log\epsilon<-1$. Łuk dobieramy po ustaleniu $\epsilon$, korzystając z CLXXII §2. Skok jest mały przez (172.1) i ograniczone $A_r$. W obu przypadkach zatrzymane karty mają wymagany zapas CXIX, liczność kosztuje $r^{o(1)}$ przed sumowaniem, a poza pasem oraz przy $\theta\to1$ korzystamy z pełnej funkcji jak w CXCII. Wysyłamy $\eta$ do zera.

## 3. Zapas części zatrzymanej i wybór jednego zwycięzcy

Niech $V=W$ lub $U$ odpowiednio, a $Q$ oznacza drugi argument maksimum w (212.1). Gdy po przejściu do podciągu $V^2(M_d-Q)$ ma nieujemną granicę rozszerzoną, wystarcza (171.1). Jego użycie nie wymaga (190.1), bo w późniejszych czasach $[\max(c,T^{-1}),2\max(c,T^{-1})]$ wszystkie usunięte składniki znikają na osi przed sumowaniem. Dla sumy zatrzymanej używamy cen jak w CXIX i obu znaków jak w XCIII.

Inaczej $M_d\le Q-\eta/V^2$ ze stałym zapasem. Wybieramy graniczny zbiór par CCXI i dowolnie mały czas regularny $z_0>0$ tak, by poziom z $h_0$ w CCXI odbiegał od $Q$ o mniej niż $\eta/(3V^2)$ dla dużych rzędów. Wybieramy krótki stały przedział $h$ wokół $h_0$, aby zachować zapas. Na karcie czasu wokół $z_0$ zmiana zatrzymanych progów kosztuje $O(W/T+b^2)$ lub $O(W/T+c^2)$, czyli $o(V^{-2})$. Poza małym otoczeniem zwycięskiej pary wszystkie części mają jednostajną stratę na swoich drogach z §2, z $\ell-z$ w miejsce $\ell$ przez ograniczenie $X\le\ell-z+o(1)$ z CLXVIII i CLXXIV. Gdy $\ell-z$ jest bardzo małe lub ujemne, stosujemy pion dla małego $\epsilon>0$. Dotyczy to również parametrów przy połączeniu gałęzi, jeśli nie są zwycięzcami.

W przypadku wyłącznego zwycięstwa skoku ustalamy $h=h_0$. Wybieramy po obu stronach $z_0$ dwa bliskie stałe czasy, w których $G_0(z)-2h$ ma przeciwne znaki, a grupy wciąż mają stratę. Na krótkim odcinku cięcia stosujemy względną zamianę z CXCII §2 **po** wyłączeniu wykładnika zależnego od położenia początku cięcia. Pierwszą niecałkowitą potęgę daje CXCIII przez (91.5). Wybieramy parzystość $p=r$ lub $r-1$ według znaku z CXCII. Jedno maksimum CLXV §3, masa 2 i prawy czas o małej masie dają oba znaki. Przy zwycięstwie grupy na ograniczonej skali analogiczna lokalizacja skoku daje stratę przez $G_0(z_0)-2h_0<0$, także gdy $h_0<0$. Na rosnącej skali wystarcza (172.1).

## 4. Powrót do amplitudy przy dodatniej cenie

Dla zwycięskiej pary $(\ell_0,\delta_0)$ wybieramy mały prostokąt wokół **tej** pary, z $\ell_0-z_0$ oddzielonym od zera i na ograniczonej skali od $1/2$. W równaniu $P_r(\ell_i,z_i(h),h)=D'_i/L_r$ używamy dokładnych działań (190.2). Lokalna odwracalność nie wymaga $\delta_0=0$. Dla granicy $F(\ell-z)+s h$, $s=\pm2$, wyznacznik mapy $(\ell,\delta)\mapsto(z,z_h)$ wynosi $-s F''/(F')^3\ne0$. Bliskość w $C^2$ na małej karcie i argument odcinka z CXC §2 dają (190.3). Maksimum dokładnych progów leży we wnętrzu wybranego otoczenia po skróceniu przedziału $h$, przez ścisłe oddzielenie poza mniejszym otoczeniem. Usuwamy zły zbiór długości $O(r^{-1/20+o(1)})$, następnie zamrażamy zwycięzcę na przedziale promienia $2r^{-1/5}$. Odległość w $u$ większa od $r^{-7/8}$ daje stratę $\gtrsim r^{1/16}$.

Na jednej drodze łączymy listę CXCI §1 wokół tego zwycięzcy, wraz z droższymi częściami w jej zasięgu. Stacjonarność i nierówność $N\Re S_i-D'_i\le0=N\Re S_*-D'_*$ dają (191.1) bez zmiany. Dla bliskich pozycji z kosztem poza prostokątem nierówność wynika z ich wyższej ceny, a nie z małości surowego działania. Na dokładnym progu w granicy
$$
 \mu=\Psi^{-1}(h+\delta_0/2)\quad\text{lub}\quad
 \mu=e^{\delta_0-2h}
$$
odpowiednio w środku karty. W (191.2) graniczny argument po normalizacji to $v(\mu)/(k\ell_0^{k-1})$, gdzie $v$ jest rzeczywistym lub górnym rozwiązaniem z (166.1), a przy rosnącej skali $v=i\sqrt{2/\mu}$. Pochodna po $h$ nie znika. Dla par zmieniających się w małym prostokącie używamy tego samego wzoru z ich parametrami i jednostajnego zapasu. Działa dobór $h_*$ z CXCI §2.

**Ważna zmiana w osłonie reszty.** Ostatni argument CXCI §3 o małej wysokości bez kosztu nie przenosi się na $\delta_0>0$. Na całej nieprzesuniętej części poza lokalnymi otoczeniami przy $|A Y|\le rT^4$ stosujemy (212.2) dla każdej części osobno, na drodze zwycięzcy dla połączonej listy. Zmiana podstawy na tej liście kosztuje co najwyżej $O(r^{1/8}T^4)$ w logarytmie przez $|u_i-u_*|\le r^{-7/8}$. Nierówność z poprzedniego akapitu daje $D'_i\ge D'_* -O_{\log}(r^{1/8})$ na liście. W ten sposób od surowej wysokości odejmujemy $D'_*$ z kosztem $o(L_r)$ i pozostaje stała strata w skali $L_r$. Na drodze przesuniętej do $|AY|\le Kr$ używamy (191.1), ze stratą poza oknem $r^{-7/20}$ co najmniej $r^{3/10}/T^C$. Dla $|AY|>Kr$ na przesunięciu i prawym łączniku działa surowy zanik $\gtrsim r\tau_0$ z CXCI, $\tau_0=1$ lub $\tau$. Pochłania $O(N\tau_0)$, gdyż $N/r\to0$. Na nieprzesuniętym ogonie z $AY>rT^4$ działa CLVI. Nie żądamy zachowania kosztu aż do nieskończoności.

Teraz (191.2) daje zamrożenie amplitudy i zmianę argumentów po zaokrągleniu o $O_{\log}(1/r)$. Przy rzeczywistym siodle dobieramy parzystość, przy parze sprzężonej fazę w jednym obrocie jak w CXCI §§3–4. Na poziomie $2q$ przy tym samym $p$ dostajemy dwa czasy o przeciwnych znakach ilorazu względem ciągłego niezerowego odniesienia. Błąd w $E_r$ od całkowitego zaokrąglenia to $O(T/r)$. Zwężamy przedział $h$ i wysyłamy $z_0$ do zera po granicy po rzędach. Otrzymujemy brakującą dolną osłonę w (212.1).

**Ograniczenia.** Gdy skala ograniczona ma wyłącznie kontakty zdegenerowane jak w CCXI §4 lub trwały remis ze skokiem bez regularnych czasów, §2 daje nadal górną osłonę. Nie uzyskano tu pełnej dolnej granicy w tym przypadku. Rosnący koszt na drugiej skali omawia [CCXIII](ALFA_CCXIII.md).
