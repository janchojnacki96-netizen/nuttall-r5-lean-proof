# Alfa CCIX · przedział szerokości r−1 również dla potęg ułamkowych

17 grudnia 2026 · [C7](PLAN_ABC_PO_CXCVIII.md) · [Punkt wyjścia](ALFA_CCII.md) · [Kryterium Tody](ALFA_LXVII.md)

**Twierdzenie.** Dla skończonych danych wymiernych CLXXX, obiecanej dodatniości na $[0,\infty)$ i $0<k\le1$ przy każdym $r\ge2$ można obliczyć całkowite $L,U$ takie, że
$$
 L\le m_f(r)\le U,\qquad U-L\le r-1.\tag{209.1}
$$
Nie korzystamy z testu równości momentów, asymptotyki przy $r\to\infty$ ani założenia $L\ge r-1$ z CCII. Dodatkowo, przy dokładnych porównaniach samych współczynników brzegowych wystarczy szerokość 1.

## 1. Warunek konieczny na pierwszą niecałkowitą potęgę

Piszmy $f(t)=F(t^k)$. Niech $\nu$ będzie najmniejszym niecałkowitym wykładnikiem z niezerowym współczynnikiem $c_\nu$ w rozwinięciu $f$ przy zerze. Jeśli takiego nie ma, przyjmujemy $\nu=\infty$. Na poziomie $m$ pierwsza niecałkowita potęga dla skończonego $\nu$ ma wykładnik $m+\nu$ i współczynnik
$$
 c_{\nu,m}=(-1)^m c_\nu\Big/\prod_{j=1}^m(\nu+j)
$$
przez [CLIII](ALFA_CLIII.md). Zakładamy $SR_r(g_s)$. Pokażemy, że
$$
 s+\nu>r-2,\qquad
 s+\nu<r-1\quad\Longrightarrow\quad (-1)^s c_\nu>0 .\tag{209.2}
$$

Najpierw obserwacja lokalna. Jeżeli $p\le r$, $m\ge s+p-1$ oraz $m+\nu>2p-2$, to $T_{p,m}>0$ łącznie z zerem. Stosujemy (202.2) do $h=g_{m-p+1}$, dla którego $SR_r$ wynika z dziedziczenia. Ma on ciągłe pochodne do rzędu $p-1$ w zerze, bo $m-p+1+\nu>p-1$. Wystarcza regularność do rzędu $p-1$, niezależnie od samej liczby wykonanych całkowań. Zanik na ogonie oraz argument rozpinania są jak w CCII. W szczególności wolno użyć (202.2) tylko do jednego rozmiaru.

Dla skończonego $\nu$ połóżmy $q=\lceil s+\nu\rceil$, $\alpha=s+\nu-q+1\in(0,1)$. Gdyby $q\le r-2$, na poziomie $m=s+q-1$ mielibyśmy $m+\nu=2q-2+\alpha$. Z obserwacji $T_{q,m}(0)>0$. W macierzy rozmiaru $q+1$ pochodne do $2q-2$ są ograniczone. Pochodna rzędu $2q$ ma postać $C t^{\alpha-2}(1+o(1))$, $C\ne0$, pochodna rzędu $2q-1$ jest $O(t^{\alpha-1})$. W rozwinięciu wyznacznika główny wyraz pochodzi wyłącznie z prawego dolnego rogu,
$$
 T_{q+1,m}(t)=(-1)^q T_{q,m}(0)C t^{\alpha-2}(1+o(1)).
$$
Pozostałe składniki są $O(t^{2\alpha-2})=o(t^{\alpha-2})$, ponieważ zawierają najwyżej dwa wpisy rzędu $2q-1$. Zgodnie z (67.1) znak musi być dodatni. Z (67.2) logarytm $T_{q+1,m}$ jest wklęsły, gdyż $q+1<r$. Jego styczna w dowolnym punkcie dodatnim ogranicza go z góry przy zerze. Wyklucza to rozbieżność. Stąd $q\ge r-1$.

## 2. Jeden możliwy nieograniczony wpis

Bierzemy $m=s+r-1$. Wtedy $m+\nu>2r-3$. W razie $m+\nu>2r-2$ poprzednia obserwacja daje wszystkie ścisłe znaki na domkniętej półosi. W pozostałym przypadku $\lambda=m+\nu\in(2r-3,2r-2)$. Obserwacja daje $T_{p,m}(0)>0$ dla $p<r$ i we wnętrzu dla $p<r$. Także $T_{r,m}(t)>0$ dla $t>0$ przez (202.2) na dodatniej półosi, gdzie mamy wszystkie pochodne. Jedynie wpis rzędu $2r-2$ jest nieograniczony. Mamy
$$
 \lim_{t\downarrow0} t^{2r-2-\lambda}T_{r,m}(t)
 =(-1)^{r-1} T_{r-1,m}(0)c_{\nu,m}
 \prod_{j=0}^{2r-3}(\lambda-j)>0.\tag{209.3}
$$
Istotnie rozwinięcie po rogu daje niezerową granicę, a znak wynika ze ścisłości we wnętrzu. Wszystkie czynniki iloczynu są dodatnie. Stąd drugi warunek (209.2). Dla przykładu $f=e^{-e^{t^k}}$, $0<k<1$, ma $c_k<0$, więc przy parzystym $r$ poziom $s=r-2$ jest wykluczony.

## 3. Certyfikacja bez rozpoznawania zera momentu

Do testu górnego na poziomie $m$ wystarczy zbadać tylko potęgi $kn\le 2r-2-m$. Dla każdej współczynnik jest skończoną sumą wymiernych wielokrotności $e^{-a_j}$. Wspólny mianownik wag sprowadza ją do wielomianu wymiernego w $e^{-1/D}$ dla całkowitego $D\ge1$. Zerowanie jest równoważne wielomianowi zerowemu przez przestępność $e$, a niezerowy znak obliczamy przedziałowo. Nie szukamy bez końca pierwszego wyrazu, jeśli wszystkie krytyczne potęgi znikają.

Jeśli nie ma potęgi niecałkowitej w badanym zakresie, sprawdzamy ścisłe znaki jak w CCII, w razie potrzeby używając poniższych szeregów przy zerze. Przy $2r-3<m+\nu<2r-2$ sprawdzamy zwykłe niższe rozmiary i ostatni wyznacznik z czynnikiem z (209.3). Umieszczamy ten czynnik w ostatnim wierszu. Wszystkie wpisy są wtedy efektywnie ciągłe na domkniętym odcinku. Dokładniej dla $k=u/v$ podstawiamy $t=x^v$. Pochodne rzędu $l>m$ pochodzą z $(-1)^m f^{(l-m)}$. W ich szeregu stosujemy do $t^{kn}$ iloczyn kolejnych $l-m$ czynników malejących od $kn$. Wyrazy całkowite niższego stopnia kasują się dokładnie. Po ewentualnym przeskalowaniu zostają nieujemne całkowite potęgi $x$. Moduły współczynników $[z^n]F$ ograniczamy przez obliczalne $\sup_{|z|=1}|F(z)|$ z sumy modułów. Dla $0\le x\le1/2$ i wykładników od $N$ w indeksie $n$ resztę ogranicza stała razy
$$
 \sum_{n\ge N}(1+n)^{2r}(1/2)^{un-v(2r-2)}.
$$
Suma ma efektywny ogon geometryczny. Pozostałe wpisy to zwykłe całki z CCII. Przy wcześniejszej osobliwości nie próbujemy wystawiać tego świadectwa na danym poziomie.

Uruchamiamy równolegle poszukiwanie negatywnych minorów wartości jak w CCII oraz powyższych świadectw górnych. Zatrzymujemy się przy $U-L\le r-1$. Jeżeli prawdziwe minimum to $s$, dolna granica ostatecznie osiągnie $s$ lub zadanie zakończy się wcześniej. Na poziomie $s+r-1$ z §§1–2 mamy zawsze świadectwo górne. Istnienie $s$ daje CCI. Zatem procedura się kończy.

## 4. Co dałoby rozstrzygnięcie wyłącznie C4

Jeżeli dodatkowo umiemy rozstrzygać znaki współczynników brzegowych wielomianowych w momentach z CLIII, możemy zatrzymać się przy $U-L\le1$. Istotnie na poziomie $s+1$ wszystkie znaki są ścisłe **we wnętrzu** przez (196.2), (67.1) i dodatni ogon. Aby potwierdzić je od lewej, rozwijamy każdy wyznacznik w $x=t^{1/v}$ do pierwszego niezerowego wyrazu szeregu Laurenta. Taki wyraz istnieje przez analityczność na wnętrzu i dodatni ogon. Znamy jego znak i można obliczyć dodatnią dolną granicę modułu. Efektywną resztę dostajemy po usunięciu biegunów ze wzoru CLIII, na przykład przez osłonę Cauchy'ego na $|x|=1$ dla skończonych iloczynów, z osłonami momentów z CCII. Daje to dodatni znak na pewnym $(0,\delta]$. Dalej wystarcza test przedziałowy na zwartym odcinku i CLXXX na ogonie. Test uruchamiamy na wszystkich poziomach, nie znając $s$.

Wariant z porównaniami brzegowymi nie wymaga szukania zer wewnętrznych do osiągnięcia dwóch sąsiednich możliwości. Rozstrzygnięcie ostatniej pary wciąż może wymagać C5. W (209.1) liczba możliwych liczb całkowitych wynosi co najwyżej $r$, a w §4 co najwyżej dwie.
