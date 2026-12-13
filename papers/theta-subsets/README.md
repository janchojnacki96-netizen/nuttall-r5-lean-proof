# Dowolne podzbiory składników theta

13 grudnia 2026 · Projekt Zrozumienie · **Dwie noty do niezależnego audytu**

Badamy minimalną liczbę całkowań ogonowych, po której suma wybranych składników theta jest regularna znakowo do zadanego rzędu. Obie noty łączą dowody analityczne z obliczeniami przedziałowymi. Nie były formalizowane w Lean.

## Kontrprzykłady

[Nota PDF](Nuttall_kontrprzyklad.pdf) · [Tekst źródłowy](Nuttall_kontrprzyklad.md) · [Kod i certyfikaty ZIP](Nuttall_kontrprzyklad_kod.zip) · [Sumy kontrolne](SHA256SUMS)

**Jedno dodatkowe całkowanie nie zawsze wystarcza.** Gdy zachowujemy dwa najmniejsze indeksy, dodanie kolejnego składnika może zwiększyć minimum o więcej niż jeden.

| Rząd | Para | Minimum pary | Trójka | Minimum trójki | Różnica |
|---:|:---:|---:|:---:|---:|---:|
| 81 | 4, 5 | 21 | 4, 5, 6 | 23 | +2 |
| 97 | 5, 6 | 7 | 5, 6, 7 | 9 | +2 |
| 117 | 5, 6 | 26 | 5, 6, 7 | 29 | +3 |
| 159 | 6, 7 | 31 | 6, 7, 8 | 36 | +5 |

W każdym z czterech przykładów różnica pozostaje większa od jednego po dołączeniu do trójki dowolnego zbioru dalszych składników, także całego nieskończonego ogona. Przykłady obalają uogólnienie na wszystkie pary i wszystkie rzędy. Otwarte pozostają pytanie o parę 1, 2 i pełną theta oraz wersja dla wszystkich dostatecznie dużych rzędów przy ustalonej parze.

### Jak odtworzyć kontrprzykład dla rzędu 81

Po rozpakowaniu archiwum z kontrprzykładami uruchom poniższe polecenia w środowisku z Pythonem 3.12 i włączonymi asercjami.

```bash
cd Nuttall_kontrprzyklad_kod
sha256sum --check SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
python minimal.py 5
```

Ten przebieg sprawdza, że parze 4, 5 wystarcza 21 całkowań, a trójka 4, 5, 6 wymaga co najmniej 23. Pełny przebieg `bash replay.sh 8` obejmuje 907 przedziałów oraz osłony dla nieskończonych ogonów. Polecenie `python crosscheck.py 4` sprawdza 18 wyznaczników drugą metodą. Szczegóły zawiera plik `README.md` w archiwum.

## Klasyfikacja dla rzędu 39 i wybrane rodziny dla rzędu 133

[Nota PDF](Nuttall_indeksy.pdf) · [Tekst źródłowy](Nuttall_indeksy.md) · [Interaktywna tabela HTML](Nuttall_wybor.html) · [Kod i certyfikaty ZIP](Nuttall_dowolne_indeksy.zip) · [Sumy kontrolne](SHA256SUMS)

### Wyniki

Dla rzędu 39 obliczenia przedziałowe i oszacowanie analityczne obejmują każdy niepusty podzbiór indeksów. Przy ustalonych dwóch najmniejszych indeksach o wagach 1 minimum pozostaje takie samo dla dowolnych niezależnych wag od 0 do 1 przy dalszych składnikach. Zmiana drugiego indeksu może zwiększyć minimum. Dla zbioru {2, 3, 4} potrzeba 22 całkowań, a dla {2, 4} potrzeba 24.

Dla rzędu 133 nowe certyfikaty obejmują pary zaczynające się od 2 z drugim indeksem od 14 oraz od 3 z drugim indeksem od 13. Nota podaje też wyniki dla pojedynczych składników i oszacowanie dla dużego pierwszego indeksu.

Wyniki dla konkretnych rzędów nie zależą od warunkowego dodatku asymptotycznego.

### Jak odtworzyć obliczenia

Aby użyć tabeli, pobierz plik HTML i otwórz go lokalnie. Aby odtworzyć certyfikaty, rozpakuj ZIP i postępuj według zawartego w nim pliku `README.md`. Użyto Pythona 3.12.16 oraz `python-flint==0.9.0`.

```bash
cd Nuttall_dowolne_indeksy
sha256sum -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python -m pip install -r requirements.txt
bash replay.sh > powtorka.log
grep '^OK' powtorka.log
python direct.py
```

Oczekiwane podsumowanie głównej weryfikacji to `OK 354 3444`. Bezpośredni test macierzy Hankela kończy się komunikatem `OK direct`. W archiwum są również dzienniki obu przebiegów.

## English

The [counterexample note](Nuttall_kontrprzyklad.pdf) gives computer-assisted counterexamples to the one-extra-integration bound for arbitrary pairs of first retained indices. At order 159, adding term 8 to terms 6 and 7 raises the minimum from 31 to 36. The original question for terms 1 and 2 versus the full theta kernel and the eventual bound for each fixed pair remain open.

The [earlier note](Nuttall_indeksy.pdf) classifies all subsets at order 39 and treats selected families at order 133. Both notes are in Polish. The accompanying archives contain the verification code, interval covers, logs and reproduction instructions. Independent review is welcome.
