# Alfa CCIII · certyfikat minimum i dwa rodzaje styku

17 grudnia 2026 · [C8](PLAN_ABC_PO_CXCVIII.md) · [Test](check_alfa_cc.py) · [Tabela liczbowa](ALFA_CXCVIII.md)

**Format świadectwa.** Podajemy dokładne $f,r,M$, dziedzinę $t\ge0$ i następujące dane.

1. Dla $M$ dowód $T_{p,M}>0$ przy $1\le p<r$ oraz $T_{r,M}\ge0$ we wszystkich $t>0$. Dołączyć odcięcie ogona i analizę odcinka albo argument globalny. Wskazać powód braku identycznych zer i ciągłość funkcji w zerze według (67.1).
2. Przy $M>0$ wskazać porażkę dla $M-1$. Wystarczy ujemna wartość testu we wnętrzu lub na brzegu przy ciągłości, zero wewnętrzne niższego rozmiaru według (67.1) albo ujemny podpisany minor wartości. Dziedziczenie z CXCIX wyklucza wszystkie niższe poziomy.
3. Dla każdej równości podać dowód symboliczny lub wyraźnie wskazać nierozstrzygnięte porównanie. Przedział obejmujący zero sam nie kończy certyfikatu.

## 1. Jedenaście powtórzeń

W każdym wierszu [CXCVIII](ALFA_CXCVIII.md) danymi są $r,a,M$ i funkcja z (197.1). Ścisłość niższych rozmiarów wynika z (197.3) i (196.2), a brak identycznych zer z CXCVII §2. Jedna zmiana znaku i ciągłość na całej prostej z CXCVII §3 pozwalają sprawdzić ostatni rozmiar w zerze. Do samego certyfikatu nie potrzeba granicy progów z §4. Skrypt pobiera wszystkie jedenaście wierszy z tabeli, ponawia rachunek ułamkowy (198.1) i porównuje także obie zapisane potęgi dwójki, gdzie występują. To powtórzenie używa tego samego modułu całek. Nie stanowi niezależnej implementacji kwadratury.

## 2. Styk w zerze

Niech $Y=e^t$, $f=Y(Y+1)e^{-Y/4}$, $r=2$, $M=0$. Mamy $f>0$ i
$$
 T_{2,0}/f^2=Y(1/4-1/(Y+1)^2).
$$
Wyrażenie znika przy $Y=1$ i jest dodatnie dla $Y>1$. Stąd minimum 0.

## 3. Styk we wnętrzu

Teraz $f_a=Y(Y^2+12)e^{-aY}$, $r=2$. Wtedy
$$
 \frac{T_{2,0}}{f_a^2}=\frac{Y}{(Y^2+12)^2}
 \big(a(Y^2+12)^2-48Y\big).
$$
Dla $a=3/8$ nawias jest równy
$$
 \tfrac38 (Y-2)^2(Y^2+4Y+36).
$$
Zatem $M=0$ mimo dokładnego zera w $t=\log 2$. Ten sam styk wyklucza $SR_3(f_a)$, bo dotyczy teraz niższego rozmiaru. Nie twierdzimy, że rozstrzyga wartość $m_{f_a}(3)$.

## 4. Dwie zmiany znaku i dodatnie minimum całkowite

Przy $a=1/3$ nawias z §3 jest dodatni przy $Y=1$, ujemny przy $Y=2$ i dodatni w nieskończoności. Funkcja $48Y/(Y^2+12)^2$ rośnie do $Y=2$, a następnie maleje, więc są dokładnie dwie zmiany znaku. Sam brzeg dawałby błędny wynik. Bezpośrednio
$$
 If_a=3e^{-Y/3}P(Y),\qquad P(Y)=Y^2+6Y+30,
$$
$$
 \frac{T_{2,1}}{(If_a)^2}
 =\frac{Y}{3P(Y)^2}(Y^4+12Y^3+78Y^2+360)>0.
$$
Zatem $m_{f_a}(2)=1$. W §§2–4 wszystkie użyte funkcje są analityczne na całej prostej, a tożsamości i dodatnie ogony wykluczają identyczne zera wymaganych rozmiarów. Wszystkie porównania w tych certyfikatach są rozstrzygnięte.

**Odtwarzanie.** Uruchomić Python 3 bez optymalizacji, z SymPy, modułami CXCIV i CXCVI oraz tabelą CXCVIII w tym samym katalogu.

~~~bash
python3 check_alfa_cc.py
~~~

Jest to format certyfikatu i zestaw weryfikowalnych przykładów. Automatyczne generowanie świadectw dla wszystkich danych wymiernych zależy nadal od C4–C5.
