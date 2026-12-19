import windows.«S1901-S2000».S1901
import windows.«S1901-S2000».S1902
import windows.«S1901-S2000».S1903
import windows.«S1901-S2000».S1904
import windows.«S1901-S2000».S1905
import windows.«S1901-S2000».S1906
import windows.«S1901-S2000».S1907
import windows.«S1901-S2000».S1908
import windows.«S1901-S2000».S1909
import windows.«S1901-S2000».S1910
import windows.«S1901-S2000».S1911
import windows.«S1901-S2000».S1912
import windows.«S1901-S2000».S1913
import windows.«S1901-S2000».S1914
import windows.«S1901-S2000».S1915
import windows.«S1901-S2000».S1916
import windows.«S1901-S2000».S1917
import windows.«S1901-S2000».S1918
import windows.«S1901-S2000».S1919
import windows.«S1901-S2000».S1920
import windows.«S1901-S2000».S1921
import windows.«S1901-S2000».S1922
import windows.«S1901-S2000».S1923
import windows.«S1901-S2000».S1924
import windows.«S1901-S2000».S1925
import windows.«S1901-S2000».S1926
import windows.«S1901-S2000».S1927
import windows.«S1901-S2000».S1928
import windows.«S1901-S2000».S1929
import windows.«S1901-S2000».S1930
import windows.«S1901-S2000».S1931
import windows.«S1901-S2000».S1932
import windows.«S1901-S2000».S1933
import windows.«S1901-S2000».S1934
import windows.«S1901-S2000».S1935
import windows.«S1901-S2000».S1936
import windows.«S1901-S2000».S1937
import windows.«S1901-S2000».S1938
import windows.«S1901-S2000».S1939
import windows.«S1901-S2000».S1940
import windows.«S1901-S2000».S1941
import windows.«S1901-S2000».S1942
import windows.«S1901-S2000».S1943
import windows.«S1901-S2000».S1944
import windows.«S1901-S2000».S1945
import windows.«S1901-S2000».S1946
import windows.«S1901-S2000».S1947
import windows.«S1901-S2000».S1948
import windows.«S1901-S2000».S1949
import windows.«S1901-S2000».S1950
import windows.«S1901-S2000».S1951
import windows.«S1901-S2000».S1952
import windows.«S1901-S2000».S1953
import windows.«S1901-S2000».S1954
import windows.«S1901-S2000».S1955
import windows.«S1901-S2000».S1956
import windows.«S1901-S2000».S1957
import windows.«S1901-S2000».S1958
import windows.«S1901-S2000».S1959
import windows.«S1901-S2000».S1960
import windows.«S1901-S2000».S1961
import windows.«S1901-S2000».S1962
import windows.«S1901-S2000».S1963
import windows.«S1901-S2000».S1964
import windows.«S1901-S2000».S1965
import windows.«S1901-S2000».S1966
import windows.«S1901-S2000».S1967
import windows.«S1901-S2000».S1968
import windows.«S1901-S2000».S1969
import windows.«S1901-S2000».S1970
import windows.«S1901-S2000».S1971
import windows.«S1901-S2000».S1972
import windows.«S1901-S2000».S1973
import windows.«S1901-S2000».S1974
import windows.«S1901-S2000».S1975
import windows.«S1901-S2000».S1976
import windows.«S1901-S2000».S1977
import windows.«S1901-S2000».S1978
import windows.«S1901-S2000».S1979
import windows.«S1901-S2000».S1980
import windows.«S1901-S2000».S1981
import windows.«S1901-S2000».S1982
import windows.«S1901-S2000».S1983
import windows.«S1901-S2000».S1984
import windows.«S1901-S2000».S1985
import windows.«S1901-S2000».S1986
import windows.«S1901-S2000».S1987
import windows.«S1901-S2000».S1988
import windows.«S1901-S2000».S1989
import windows.«S1901-S2000».S1990
import windows.«S1901-S2000».S1991
import windows.«S1901-S2000».S1992
import windows.«S1901-S2000».S1993
import windows.«S1901-S2000».S1994
import windows.«S1901-S2000».S1995
import windows.«S1901-S2000».S1996
import windows.«S1901-S2000».S1997
import windows.«S1901-S2000».S1998
import windows.«S1901-S2000».S1999
import windows.«S1901-S2000».S2000

namespace Direct300.Proof.G20
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block18 : Solved Direct300.G20.b18 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1901.solved
              (Solved.join S1902.solved S1903.solved))
            (Solved.join
              S1904.solved
              (Solved.join S1905.solved S1906.solved)))
          (Solved.join
            (Solved.join
              S1907.solved
              (Solved.join S1908.solved S1909.solved))
            (Solved.join
              S1910.solved
              (Solved.join S1911.solved S1912.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1913.solved
              (Solved.join S1914.solved S1915.solved))
            (Solved.join
              S1916.solved
              (Solved.join S1917.solved S1918.solved)))
          (Solved.join
            (Solved.join
              S1919.solved
              (Solved.join S1920.solved S1921.solved))
            (Solved.join
              (Solved.join S1922.solved S1923.solved)
              (Solved.join S1924.solved S1925.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1926.solved
              (Solved.join S1927.solved S1928.solved))
            (Solved.join
              S1929.solved
              (Solved.join S1930.solved S1931.solved)))
          (Solved.join
            (Solved.join
              S1932.solved
              (Solved.join S1933.solved S1934.solved))
            (Solved.join
              S1935.solved
              (Solved.join S1936.solved S1937.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1938.solved
              (Solved.join S1939.solved S1940.solved))
            (Solved.join
              S1941.solved
              (Solved.join S1942.solved S1943.solved)))
          (Solved.join
            (Solved.join
              S1944.solved
              (Solved.join S1945.solved S1946.solved))
            (Solved.join
              (Solved.join S1947.solved S1948.solved)
              (Solved.join S1949.solved S1950.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1951.solved
              (Solved.join S1952.solved S1953.solved))
            (Solved.join
              S1954.solved
              (Solved.join S1955.solved S1956.solved)))
          (Solved.join
            (Solved.join
              S1957.solved
              (Solved.join S1958.solved S1959.solved))
            (Solved.join
              S1960.solved
              (Solved.join S1961.solved S1962.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1963.solved
              (Solved.join S1964.solved S1965.solved))
            (Solved.join
              S1966.solved
              (Solved.join S1967.solved S1968.solved)))
          (Solved.join
            (Solved.join
              S1969.solved
              (Solved.join S1970.solved S1971.solved))
            (Solved.join
              (Solved.join S1972.solved S1973.solved)
              (Solved.join S1974.solved S1975.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S1976.solved
              (Solved.join S1977.solved S1978.solved))
            (Solved.join
              S1979.solved
              (Solved.join S1980.solved S1981.solved)))
          (Solved.join
            (Solved.join
              S1982.solved
              (Solved.join S1983.solved S1984.solved))
            (Solved.join
              S1985.solved
              (Solved.join S1986.solved S1987.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S1988.solved
              (Solved.join S1989.solved S1990.solved))
            (Solved.join
              S1991.solved
              (Solved.join S1992.solved S1993.solved)))
          (Solved.join
            (Solved.join
              S1994.solved
              (Solved.join S1995.solved S1996.solved))
            (Solved.join
              (Solved.join S1997.solved S1998.solved)
              (Solved.join S1999.solved S2000.solved)))))))

end Direct300.Proof.G20
