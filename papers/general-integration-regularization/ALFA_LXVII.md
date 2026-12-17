# Alfa LXVII · słaby znak, zera wewnętrzne i nierówność Tody

17 grudnia 2026 · [G00](README.md#g00) · [Kryterium wystarczające](ALFA_XXI.md) · [Zastosowanie](ALFA_LXXI.md) · [Testy](check_alfa_lxvii_lxix.py)

**Lemat dokładny.** Niech $g$ będzie rzeczywista i ciągła na $[0,\infty)$, analityczna na $(0,\infty)$. Piszmy $\epsilon_j=(-1)^{j(j-1)/2}$ oraz
$$
 T_0=1,\qquad T_j(t)=\epsilon_j\det[g^{(i+l)}(t)]_{i,l=0}^{j-1}.
$$
Zakładamy, że żaden z $T_1,\ldots,T_r$ nie znika tożsamościowo. Dla $g=I^mf$ z XL.1 wystarcza znany ścisły znak na ogonie. Przy definicji [G00](README.md#g00) mamy
$$
 \boxed{SR_r(g)\quad\Longleftrightarrow\quad
 T_j(t)>0\ (1\le j<r),\qquad T_r(t)\ge0\qquad(t>0).}
\tag{67.1}
$$
Na lewym końcu półosi nie wymagamy ścisłości. Jest to argument dla skończonego $r$, bez hipotez o konturach lub o granicy minimum.

## 1. Dlaczego niższy rząd nie może dotknąć zera

Z $SR_r$ przez zlewanie obu wykazów węzłów mamy $T_j\ge0$. Przez zlewanie tylko węzłów kolumnowych w zerze wszystkie wyznaczniki wartości funkcji $g,g',\ldots,g^{(j-1)}$ w rosnących dodatnich punktach mają słaby znak $\epsilon_j$. Oba wnioski wynikają z różnic dzielonych, z dodatnimi czynnikami normalizującymi.

Załóżmy, że w $t_0>0$ mamy $T_j(t_0)=0$ dla pewnego $j<r$, i weźmy najmniejsze takie $j$. Dla $j=1$ pusty wyznacznik ma wartość 1. Przez $T_{j-1}(t_0)>0$ istnieje funkcja
$$
 u=g^{(j-1)}+\sum_{l=0}^{j-2}c_l g^{(l)}
$$
z zerem rzędu $n\ge j$ w $t_0$. Pierwsze $j-1$ warunków wyznaczają współczynniki, następny wynika z zerowania $T_j$. Rząd jest skończony przez analityczność i założenie o $T_j$. Niech $u(t_0+x)=c x^n+O(x^{n+1})$, $c\ne0$. Rozwinięcie po ostatniej kolumnie wrońskianu daje dla $T_j$ rząd $d=n-j+1$, bo współczynnik przy $u^{(j-1)}$ nie znika. Słaby znak wymusza parzyste $d\ge2$.

W wyznaczniku wartości rozmiaru $j+1$ ostatnie dwie kolumny zamieniamy na $u,u'$. To operacja trójkątna z przekątną 1. Zlewamy $j-1$ wierszy w $t_0$ i dzielimy przez dodatnią Vandermonde'a w tej grupie. W jej dwóch ostatnich kolumnach są zera, bo $n-1\ge j-1$. Pozostały czynnik z pierwszych kolumn jest niezerowy i wspólny dla obu poniższych ustawień. Dwa dodatkowe punkty oznaczamy przesunięciami od $t_0$, gdzie $s>0$ jest małe.

- Dla $s,2s$ wyznacznik z $u,u'$ ma wyraz wiodący $-n c^2 2^{n-1}s^{2n-1}$.
- Dla $-s,s$ ma wyraz wiodący $2n c^2(-1)^n s^{2n-1}$. Do wyłączenia grupy zlanej trzeba jeszcze przenieść pierwszy wiersz za $j-1$ wierszy, co daje $(-1)^{j-1}$.

Stosunek znaków wynosi $(-1)^{n+j}=-1$ przez parzystość $d$. Dwa niezerowe wyznaczniki graniczne mają przeciwne znaki, co przeczy słabemu znakowi rozmiaru $j+1$. Działa to również dla $j=1$ bez żadnego zlewania. Dowód używa węzłów po obu stronach $t_0$.

**Kontrprzykład dla samych słabych nierówności.** Niech $g(t)=\exp(-(t-1)^4)$, $x=t-1$. Wówczas $T_2=12x^2g^2$, $T_3=(288x^2+3456x^6)g^3$. Oba są nieujemne. Weźmy jednak w obu zmiennych te same trzy węzły $1/2-h,1/2,1/2+h$, gdzie $h^4=\log(16/15)/2<1/16$. Przy $A=(15/16)^8$, $B=\sqrt{15/16}$ zwykły wyznacznik to
$$
 \det\begin{pmatrix}A&B&1\\B&1&B\\1&B&A\end{pmatrix}
 =(A-1)(A+1-2B^2)>0 .
$$
Oba czynniki są ujemne. Ponieważ $\epsilon_3=-1$, jądro nie jest $SR_3$. Zero $T_2$ we wnętrzu rzeczywiście ma znaczenie.

## 2. Wystarczalność z ostatnim słabym znakiem

Dla analitycznych funkcji $f_1,\ldots,f_n$ o początkowych wrońskianach jednego ustalonego znaku dla każdego rozmiaru, ścisłych do $n-1$ i słabego dla $n$, przy czym ostatni wrońskian nie znika tożsamościowo, wyznaczniki wartości w rozdzielonych węzłach mają odpowiednie słabe znaki. Przy $n\ge2$ ostatni wyznacznik jest nawet ścisły. Można to zobaczyć, mnożąc poszczególne kolumny przez znaki tak, by każdy początkowy wrońskian był nieujemny. Dzielimy wiersze przez $f_1>0$, po czym od końca odejmujemy wiersz poprzedni. Pozostaje całka z wyznacznika wartości $(f_l/f_1)'$, $2\le l\le n$, po iloczynie kolejnych przedziałów między węzłami. Ich początkowe wrońskiany rozmiaru $j$ są pierwotnymi rozmiaru $j+1$ podzielonymi przez $f_1^{j+1}$. Indukcja kończy się całką z nieujemnej funkcji analitycznej nieznikającej tożsamościowo, dodatnią na każdym przedziale dodatniej długości. Dla $n=1$ wystarcza sam słaby znak.

Stosujemy argument dwukrotnie jak w XXI §1, najpierw do pochodnych $g$ w przesuniętych punktach, następnie do przesunięć $g$ jako funkcji pozostałej zmiennej. Brzeg uzyskujemy przez ciągłość. To kończy dowód (67.1).

## 3. Test trzech czasów

Tożsamość Desnanota i Jacobiego zastosowana do macierzy rozmiaru $j+1$ z usuwaniem dwóch ostatnich indeksów daje
$$
 T_j T_j''-(T_j')^2=-T_{j-1}T_{j+1}.
\tag{67.2}
$$
Różniczkując wyznacznik, zostawiamy jedynie zmianę ostatniego wiersza, przy drugim różniczkowaniu zmieniamy ostatnią kolumnę. Minus pochodzi od $\epsilon_{j-1}\epsilon_{j+1}=-1$. Zatem przy $SR_r$ dla każdego $1\le j<r$ logarytm $T_j$ jest wklęsły we wnętrzu. W szczególności
$$
 T_j(t)^2\ \ge\ T_j(t-s)\,T_j(t+s)\qquad(0<s<t).
\tag{67.3}
$$
Nierówność pozostaje prawdziwa po pomnożeniu $T_j$ przez dodatnie $C e^{\alpha t}$. W [LXXI](ALFA_LXXI.md) używamy jej po zmianie skali czasu oraz po takim usunięciu dużego czynnika. Dowolny czynnik zależny od czasu mógłby zepsuć (67.3). Dlatego [LXX](ALFA_LXX.md) oblicza również krzywiznę czynnika odniesienia.
