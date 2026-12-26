# Kontrola pierwszej serii Lambda

26 grudnia 2026 · [plan 63 zadań](README.md)

## Odtworzenie testów

Uruchomiono z katalogu tej noty w Pythonie 3.12.16 z SymPy 1.14.0 bez wyłączania asercji. Wszystkie sześć poleceń zakończyło się kodem 0. Skrypty używają wyłącznie danych wpisanych w kodzie i arytmetyki dokładnej. Testy skończone sprawdzają wskazane rachunki. Nie certyfikują przejść granicznych.

```bash
python check_lambda_I.py
python check_lambda_II.py
python check_lambda_III.py
python check_lambda_IV.py
python check_lambda_V.py
python check_lambda_VI.py
```

| Plik | Zakres i wynik |
|---|---|
| [I](check_lambda_I.py) | Cztery przedziały dla czwartej pochodnej logarytmu. Dolne granice marginesów po uwzględnieniu błędów to 3,296, 3,896, 2,596 i 1,846. |
| [II](check_lambda_II.py) | Wymierne majoranty norm mniejsze niż 0,95 i 0,99. Osiem wierszy kongruencji i 64 współczynniki modelu Gaussa. |
| [III](check_lambda_III.py) | Rzędy 2–6, stopnie 1, 4, 9, 16, 25. Dodatkowo współczynnik wiodący, orbita, kongruencja i Toda. |
| [IV](check_lambda_IV.py) | Model z remisem dla dowolnej dodatniej częstości oraz model z biegunami wielokrotnymi. Sprawdzono znaki, filtr i przejście od odwrotności do pochodnej logarytmicznej. |
| [V](check_lambda_V.py) | Suma w majorancie dla 1–119 i 2–31, przekształcenie pochodnych dla jednomianów stopni 1–14 oraz iloczyn Tody dla dwóch modeli do rzędu 7. |
| [VI](check_lambda_VI.py) | Cztery iloczyny skończone z parą sprzężoną. Porównanie macierzy dualnych i wyjściowych do rzędu 9. Sprawdzenie filtra na odległych odcinkach w modelach. |

## Zależności i zadania do audytu

1. **I i IIIb.** Sprawdzić przejście od pochodnych do minorów addytywnych oraz znaki antyprzekątnej w blokach przy zerze. W IIIb §4 trzeba sprawdzić niezerowość pomocniczego minora dla konkretnego parametru przed użyciem wyniku ogólnego. Wyjątki mogą zależeć od rzędu. Kryterium z I §7 obowiązuje bez wykluczania dodatkowych wyjątków w swoich przedziałach.
2. **II.** Sprawdzić normalizację z [R5](https://github.com/janchojnacki96-netizen/nuttall-r5-lean-proof/blob/dfaede6d37bb019d97a223d500cbade407e0f994/W5/AnalyticTargets.lean), transpozycję algebraiczną w (3) i oszacowanie wiersza operatorów. W oszacowaniu dla samej Φ trzeba używać wagi czwartej potęgi indeksu sumowania. Nie zamieniać jej na kwadrat występujący po jednym całkowaniu.
3. **III.** Kontrolować wspólny argument przy zmianie parametru. Wersja Laxa jest formalna. Warunek małej poprawki wymaga osobnego dowodu dla rzeczywistych danych theta.
4. **IV.** Sprawdzić zanik na ramionach konturu, szeregi w (8), gęstość wielomianów i dokładne znaczenie krotności. W (9) liczymy różne pary. G6 pozostaje otwarte, bo skończone modele nie są obliczeniami rzeczywistego jądra dualnego.
5. **V.** Odtworzyć kompensację dwóch pochodnych przez sumę po niższych rzędach i jednostajną analizę siodła dla ilorazu liczby całkowań do Y dążącego do zera. W kroku do wspólnego dodatniego progu użyto argumentu przez sprzeczność. Do obliczeń potrzebne są jeszcze efektywne stałe.
6. **VI.** Sprawdzić współczynnik w dualności, remisy na pierwszym okręgu i dyskretny argument o liczbie zmian znaku. Wynik liczbowy używa [twierdzenia 1 Platta i Trudgiana](https://arxiv.org/pdf/2004.09765), bez ponownego przeprowadzenia ich obliczeń. Brak ręcznie wyliczonego progu w r.
7. **F9 i H.** Nie ma dowodu rzadkości zmian znaku w każdej kolumnie ani dodatniej półokreśloności wszystkich macierzy z IV. Nie można też przenieść progu z V na VI przez utożsamienie zmiennych. Audyt końcowy, formalizacja i publikacja pozostają otwarte.

## Następny test

Dla parametru 1/2 wyznaczyć na dysku z V §1 jawne majoranty dwóch norm z (2) przy skończonym x. Prowadzi to do sprawdzalnej granicy dla zadanych par rzędu i liczby całkowań. Równolegle dla VI badać liczbę indeksów o niedodatnim iloczynie kolejnych wyrazów na odcinkach od R do 2R. Oszacowanie tej liczby przez funkcję rosnącą wolniej niż R dla każdego ustalonego n wystarczyłoby do punktu 2 przez sumowanie na odcinkach dwójkowych.
