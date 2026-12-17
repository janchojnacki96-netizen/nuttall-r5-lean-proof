# Alfa CCXLI · wymierny certyfikator pierwszej całki na całej półosi

17 grudnia 2026 · [Program](certify_alfa_ccxli.py) · [Plan C4–C5](PLAN_ABC_PO_CXCVIII.md) · [Wspólny czynnik](ALFA_CCXXXVIII.md) · [Dowolne minimum](ALFA_CCXXXIX.md) · [Ograniczenie liczby wyjątków](ALFA_CCXL.md)

**Zakres.** Wejście to $r\ge1$, $A>0$ wymierne i skończony wielomian Laurenta $P\in\mathbb Q[s,s^{-1}]$, $s=Ae^t$. Program sprawdza dodatniość $f=e^{-s}P(s)$, dokładnie rozstrzyga poziom zerowy i bada $If$. Zwraca minimum 0 lub 1, dolną granicę 2 albo brak decyzji przy zadanym limicie. Oblicza na liczbach wymiernych, bez odcinania półosi. Poniżej podajemy warunek zakończenia przy zwiększaniu limitu.

## 1. Dwie funkcje wymierne dla wszystkich $s>0$

Niech
$$
 L_n(x)=\sum_{j=0}^n\binom nj\frac{(-x)^j}{j!},\qquad
 J_n(s)=\int_0^\infty e^{-x}\frac{L_n(x)^2-L_n(-s)^2}{x+s}\,dx .
$$
Iloraz pod całką jest wielomianem w $x,s$. Program zastępuje każde $x^j$ przez $j!$ po wykonaniu dokładnego dzielenia. Dla $a_n=-sJ_n$, $b_n=sL_n(-s)^2$ mamy
$$
 \boxed{\quad \frac{a_n}{b_n}<R_1(s)<\frac{a_n+1}{b_n}\quad(s>0).} \tag{241.1}
$$
Istotnie różnica od lewej granicy to
$$
 \frac{1}{L_n(-s)^2}\int_0^\infty\frac{e^{-x}L_n(x)^2}{s+x}\,dx .
$$
Jest dodatnia, a zastąpienie $s+x$ przez $s$ daje ścisłe ograniczenie górne. Używamy $\int_0^\infty e^{-x}L_n(x)^2\,dx=1$. Z reguły Leibniza $e^{-x}L_n(x)=(d/dx)^n(e^{-x}x^n)/n!$. Po $n$ całkowaniach przez części jedyny potrzebny współczynnik to $L_n^{(n)}=(-1)^n$. Wyrazy brzegowe znikają ze względu na $x^n$ i wykładniczą.

Dla ustalonego $j\le n$ mamy $L_n(-s)\ge\binom nj s^j/j!$ oraz $L_n(-s)\ge1+ns$ dla $n\ge1$. Zatem dla dowolnego całkowitego $D\ge0$ i $A>0$
$$
 \sup_{s\ge A}\frac{(1+s)^D}{b_n(s)}\longrightarrow0 . \tag{241.2}
$$
Wystarczy wybrać $j\ge1$ z $2j+1\ge D$. To równoczesna kontrola także przy rosnących wielomianowo mnożnikach.

## 2. Decyzja o poziomie i znaczenie braku decyzji

Niech $U=s^b e^{ps}T_p(If)=a(s)+b_1(s)R_1(s)$ z $a,b_1$ wielomianami wymiernymi. Program używa wspólnej potęgi oczyszczającej każdy wpis, następnie liczy wyznacznik. Jeżeli $b_1=0$, wystarcza bezpośredni test wielomianowy. W przeciwnym razie obliczamy
$$
 C=\operatorname{monic\,gcd}(a,b_1),\qquad V=a b_n+b_1 a_n.
$$

1. Dla $p<r$ każde zero $C$ w $s>A$ wyklucza sukces. Gdy $V$ i $V+b_1$ są nieujemne na $[A,\infty)$, wyrażenie $b_nU$ jest ich **ściśle wewnętrzną kombinacją wypukłą** punktowo dzięki (241.1). Równość wymaga ich jednoczesnego zera, więc dokładnie zera $C$. Dla $p=r$ jest ono dopuszczalne. Zera w $s=A$ nie wykluczają sukcesu.
2. Niech $b_1^+$ będzie sumą wyrazów z dodatnimi współczynnikami w $b_1$. Mamy $b_n U\le V+b_1^+$ dla $s>0$. Jeśli prawa strona jest gdziekolwiek ujemna na $[A,\infty)$, poziom zawodzi. Ujemność na samym brzegu też daje ujemność we wnętrzu.
3. Dla niezerowego wielomianu o dodatnim współczynniku wiodącym nieujemność na $[A,\infty)$ odpowiada brakowi zer nieparzystej krotności w $s>A$. Ścisłość we wnętrzu wymaga braku wszystkich takich pierwiastków, również parzystej krotności. Dzielimy najpierw przez wszystkie czynniki $s-A$. Następnie dla każdej części rozkładu bezkwadratowego liczymy rzeczywiste pierwiastki na półosi. Tak samo rozstrzygamy poziom 0 bez (241.1). Przy kontroli dodatniości wejścia wymagamy dodatkowo $P(A)>0$.

**Kiedy rosnące $n$ wystarczą.** Każda ściśle ujemna wartość prowadzi do odmowy po skończonej liczbie kroków przez zbieżność w tym punkcie. Jeśli w rozmiarze $p$ znak jest poprawny, a $U/C$ nie znika na $[A,\infty)$, to $U/C>0$ na tym odcinku przez dodatni ogon. Moniczny $C$ jest wtedy nieujemny wszędzie. Dla dużego $s$ mamy $U/C\sim c s^\gamma$, $c>0$, z [CC §2](ALFA_CC.md), gdyż po wyjęciu wykładniczej w jednej wadze pozostają potęgi $s$. Na zwartym odcinku $U/C$ ma ściśle dodatnie minimum. Z (241.2) błąd obu granic dla ilorazu, najwyżej $|b_1/C|/b_n$, jest jednostajnie mniejszy niż $U/C$ dla dostatecznie dużego $n$. Po pomnożeniu z powrotem przez $C$ oba sprawdzane wielomiany są nieujemne, również w dokładnych zerach $C$. Ten wniosek obejmuje dowolne krotności wymuszone przez wspólny czynnik.

Jeżeli $U/C$ ma zero przy $s=A$ lub w punkcie styku we wnętrzu, test dodatni może nie zadziałać dla żadnego $n$. Przy zerze niższego rozmiaru bez zmiany znaku poza $C$ można równolegle szukać ujemnego minora wartości jak w [CXCIX](ALFA_CXCIX.md). Program nie prowadzi tego drugiego szukania. Odpowiedź o braku decyzji nie potwierdza wystąpienia równości.

## 3. Uruchomienie

Wymagane są Python 3 i SymPy. Lista współczynników zaczyna się od potęgi wskazanej przez opcję `--lowest`, domyślnie od 0. Podajemy liczby całkowite lub ułamki. Ostatnia liczba w wierszu wyniku dla poziomu 1, jeśli występuje, to użyte $n$.

```bash
python3 certify_alfa_ccxli.py
python3 certify_alfa_ccxli.py --A 1/2 --rank 4 --coeff 1 2 --max-n 1
python3 certify_alfa_ccxli.py --A 1/2 --rank 2 --coeff 1 0 0 0 1 --max-n 0
```

| Dane | Wynik |
|---|---|
| (238.2), $r=3$, $A=99/100,\,1-10^{-21},\,1$ | $m=1$ w każdym przypadku, wystarcza $n=0$ |
| $P=1+2s$, $A=1/2$, $r=4$ | Przy limicie 0 brak decyzji, przy limicie 1 dokładnie $m=1$ |
| $P=1+s^4$, $A=1/2$, $r=2$ | $m\ge2$ już dla $n=0$. Dalsze poziomy pozostają do sprawdzenia. |

Pierwsze wywołanie odtwarza też sześć przypadków [CCXL §6](ALFA_CCXL.md), w tym obie granice. Zapis wyniku jest skrótem. Do odtworzenia certyfikatu wystarczają dane wejściowe, poziom, rozmiar i liczba $n$, ponieważ wszystkie wielomiany powstają przez skończone działania wymierne.

## 4. Precyzyjny zakres pozostałej trudności

W przypadku $b_1\ne0$ po podzieleniu $a,b_1$ przez $C$ oznaczmy wyniki przez $A_0,B_0$. W zerze ilorazu $U/C$ musi zachodzić $B_0\ne0$, bo obydwa wielomiany są względnie pierwsze. W razie wielokrotnego zera we wnętrzu z [CCIV (204.2)](ALFA_CCIV.md) dodatkowo
$$
 s\big(B_0 A_0'-(B_0'+B_0)A_0\big)-B_0^2=0.
$$
Ten wielomian nie jest zerowy, bo w przeciwnym razie wymierna funkcja $-A_0/B_0$ spełniałaby $y'=y-1/s$. Biegun w zerze podnosi rząd po lewej o 1, a przy regularności prawa strona ma biegun. Zatem poza zerami wymuszonymi wystarczyłoby rozpoznać w skończonej liście punktów algebraicznych $\alpha$ dokładne trafienia $R_1(\alpha)=-A_0(\alpha)/B_0(\alpha)$, w tym w $A$. Po takim teście działa podział CCIV.

Dla zmiennych wymiernych $a>0,q$ porównania $R_1(a)=q$ nie można po prostu wykluczyć z ogólnego problemu minimum przez zmianę algorytmu, jak pokazuje [CCXXI](ALFA_CCXXI.md). W wyższych całkach pozostają również kombinacje wielu momentów i nieznane punkty styku. Wyniki CCXXXVIII–CCXLI nie rozstrzygają tych pytań dla wszystkich wejść.
