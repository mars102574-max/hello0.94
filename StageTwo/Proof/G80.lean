import windows.«S7901-S8000».S7901
import windows.«S7901-S8000».S7902
import windows.«S7901-S8000».S7903
import windows.«S7901-S8000».S7904
import windows.«S7901-S8000».S7905
import windows.«S7901-S8000».S7906
import windows.«S7901-S8000».S7907
import windows.«S7901-S8000».S7908
import windows.«S7901-S8000».S7909
import windows.«S7901-S8000».S7910
import windows.«S7901-S8000».S7911
import windows.«S7901-S8000».S7912
import windows.«S7901-S8000».S7913
import windows.«S7901-S8000».S7914
import windows.«S7901-S8000».S7915
import windows.«S7901-S8000».S7916
import windows.«S7901-S8000».S7917
import windows.«S7901-S8000».S7918
import windows.«S7901-S8000».S7919
import windows.«S7901-S8000».S7920
import windows.«S7901-S8000».S7921
import windows.«S7901-S8000».S7922
import windows.«S7901-S8000».S7923
import windows.«S7901-S8000».S7924
import windows.«S7901-S8000».S7925
import windows.«S7901-S8000».S7926
import windows.«S7901-S8000».S7927
import windows.«S7901-S8000».S7928
import windows.«S7901-S8000».S7929
import windows.«S7901-S8000».S7930
import windows.«S7901-S8000».S7931
import windows.«S7901-S8000».S7932
import windows.«S7901-S8000».S7933
import windows.«S7901-S8000».S7934
import windows.«S7901-S8000».S7935
import windows.«S7901-S8000».S7936
import windows.«S7901-S8000».S7937
import windows.«S7901-S8000».S7938
import windows.«S7901-S8000».S7939
import windows.«S7901-S8000».S7940
import windows.«S7901-S8000».S7941
import windows.«S7901-S8000».S7942
import windows.«S7901-S8000».S7943
import windows.«S7901-S8000».S7944
import windows.«S7901-S8000».S7945
import windows.«S7901-S8000».S7946
import windows.«S7901-S8000».S7947
import windows.«S7901-S8000».S7948
import windows.«S7901-S8000».S7949
import windows.«S7901-S8000».S7950
import windows.«S7901-S8000».S7951
import windows.«S7901-S8000».S7952
import windows.«S7901-S8000».S7953
import windows.«S7901-S8000».S7954
import windows.«S7901-S8000».S7955
import windows.«S7901-S8000».S7956
import windows.«S7901-S8000».S7957
import windows.«S7901-S8000».S7958
import windows.«S7901-S8000».S7959
import windows.«S7901-S8000».S7960
import windows.«S7901-S8000».S7961
import windows.«S7901-S8000».S7962
import windows.«S7901-S8000».S7963
import windows.«S7901-S8000».S7964
import windows.«S7901-S8000».S7965
import windows.«S7901-S8000».S7966
import windows.«S7901-S8000».S7967
import windows.«S7901-S8000».S7968
import windows.«S7901-S8000».S7969
import windows.«S7901-S8000».S7970
import windows.«S7901-S8000».S7971
import windows.«S7901-S8000».S7972
import windows.«S7901-S8000».S7973
import windows.«S7901-S8000».S7974
import windows.«S7901-S8000».S7975
import windows.«S7901-S8000».S7976
import windows.«S7901-S8000».S7977
import windows.«S7901-S8000».S7978
import windows.«S7901-S8000».S7979
import windows.«S7901-S8000».S7980
import windows.«S7901-S8000».S7981
import windows.«S7901-S8000».S7982
import windows.«S7901-S8000».S7983
import windows.«S7901-S8000».S7984
import windows.«S7901-S8000».S7985
import windows.«S7901-S8000».S7986
import windows.«S7901-S8000».S7987
import windows.«S7901-S8000».S7988
import windows.«S7901-S8000».S7989
import windows.«S7901-S8000».S7990
import windows.«S7901-S8000».S7991
import windows.«S7901-S8000».S7992
import windows.«S7901-S8000».S7993
import windows.«S7901-S8000».S7994
import windows.«S7901-S8000».S7995
import windows.«S7901-S8000».S7996
import windows.«S7901-S8000».S7997
import windows.«S7901-S8000».S7998
import windows.«S7901-S8000».S7999
import windows.«S7901-S8000».S8000

namespace Direct300.Proof.G80
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G80.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7901.solved
              (Solved.join S7902.solved S7903.solved))
            (Solved.join
              S7904.solved
              (Solved.join S7905.solved S7906.solved)))
          (Solved.join
            (Solved.join
              S7907.solved
              (Solved.join S7908.solved S7909.solved))
            (Solved.join
              S7910.solved
              (Solved.join S7911.solved S7912.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7913.solved
              (Solved.join S7914.solved S7915.solved))
            (Solved.join
              S7916.solved
              (Solved.join S7917.solved S7918.solved)))
          (Solved.join
            (Solved.join
              S7919.solved
              (Solved.join S7920.solved S7921.solved))
            (Solved.join
              (Solved.join S7922.solved S7923.solved)
              (Solved.join S7924.solved S7925.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7926.solved
              (Solved.join S7927.solved S7928.solved))
            (Solved.join
              S7929.solved
              (Solved.join S7930.solved S7931.solved)))
          (Solved.join
            (Solved.join
              S7932.solved
              (Solved.join S7933.solved S7934.solved))
            (Solved.join
              S7935.solved
              (Solved.join S7936.solved S7937.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7938.solved
              (Solved.join S7939.solved S7940.solved))
            (Solved.join
              S7941.solved
              (Solved.join S7942.solved S7943.solved)))
          (Solved.join
            (Solved.join
              S7944.solved
              (Solved.join S7945.solved S7946.solved))
            (Solved.join
              (Solved.join S7947.solved S7948.solved)
              (Solved.join S7949.solved S7950.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7951.solved
              (Solved.join S7952.solved S7953.solved))
            (Solved.join
              S7954.solved
              (Solved.join S7955.solved S7956.solved)))
          (Solved.join
            (Solved.join
              S7957.solved
              (Solved.join S7958.solved S7959.solved))
            (Solved.join
              S7960.solved
              (Solved.join S7961.solved S7962.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7963.solved
              (Solved.join S7964.solved S7965.solved))
            (Solved.join
              S7966.solved
              (Solved.join S7967.solved S7968.solved)))
          (Solved.join
            (Solved.join
              S7969.solved
              (Solved.join S7970.solved S7971.solved))
            (Solved.join
              (Solved.join S7972.solved S7973.solved)
              (Solved.join S7974.solved S7975.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7976.solved
              (Solved.join S7977.solved S7978.solved))
            (Solved.join
              S7979.solved
              (Solved.join S7980.solved S7981.solved)))
          (Solved.join
            (Solved.join
              S7982.solved
              (Solved.join S7983.solved S7984.solved))
            (Solved.join
              S7985.solved
              (Solved.join S7986.solved S7987.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7988.solved
              (Solved.join S7989.solved S7990.solved))
            (Solved.join
              S7991.solved
              (Solved.join S7992.solved S7993.solved)))
          (Solved.join
            (Solved.join
              S7994.solved
              (Solved.join S7995.solved S7996.solved))
            (Solved.join
              (Solved.join S7997.solved S7998.solved)
              (Solved.join S7999.solved S8000.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7901.body_pages
              (Pages.join S7902.body_pages S7903.body_pages))
            (Pages.join
              S7904.body_pages
              (Pages.join S7905.body_pages S7906.body_pages)))
          (Pages.join
            (Pages.join
              S7907.body_pages
              (Pages.join S7908.body_pages S7909.body_pages))
            (Pages.join
              S7910.body_pages
              (Pages.join S7911.body_pages S7912.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7913.body_pages
              (Pages.join S7914.body_pages S7915.body_pages))
            (Pages.join
              S7916.body_pages
              (Pages.join S7917.body_pages S7918.body_pages)))
          (Pages.join
            (Pages.join
              S7919.body_pages
              (Pages.join S7920.body_pages S7921.body_pages))
            (Pages.join
              (Pages.join S7922.body_pages S7923.body_pages)
              (Pages.join S7924.body_pages S7925.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7926.body_pages
              (Pages.join S7927.body_pages S7928.body_pages))
            (Pages.join
              S7929.body_pages
              (Pages.join S7930.body_pages S7931.body_pages)))
          (Pages.join
            (Pages.join
              S7932.body_pages
              (Pages.join S7933.body_pages S7934.body_pages))
            (Pages.join
              S7935.body_pages
              (Pages.join S7936.body_pages S7937.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7938.body_pages
              (Pages.join S7939.body_pages S7940.body_pages))
            (Pages.join
              S7941.body_pages
              (Pages.join S7942.body_pages S7943.body_pages)))
          (Pages.join
            (Pages.join
              S7944.body_pages
              (Pages.join S7945.body_pages S7946.body_pages))
            (Pages.join
              (Pages.join S7947.body_pages S7948.body_pages)
              (Pages.join S7949.body_pages S7950.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7951.body_pages
              (Pages.join S7952.body_pages S7953.body_pages))
            (Pages.join
              S7954.body_pages
              (Pages.join S7955.body_pages S7956.body_pages)))
          (Pages.join
            (Pages.join
              S7957.body_pages
              (Pages.join S7958.body_pages S7959.body_pages))
            (Pages.join
              S7960.body_pages
              (Pages.join S7961.body_pages S7962.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7963.body_pages
              (Pages.join S7964.body_pages S7965.body_pages))
            (Pages.join
              S7966.body_pages
              (Pages.join S7967.body_pages S7968.body_pages)))
          (Pages.join
            (Pages.join
              S7969.body_pages
              (Pages.join S7970.body_pages S7971.body_pages))
            (Pages.join
              (Pages.join S7972.body_pages S7973.body_pages)
              (Pages.join S7974.body_pages S7975.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7976.body_pages
              (Pages.join S7977.body_pages S7978.body_pages))
            (Pages.join
              S7979.body_pages
              (Pages.join S7980.body_pages S7981.body_pages)))
          (Pages.join
            (Pages.join
              S7982.body_pages
              (Pages.join S7983.body_pages S7984.body_pages))
            (Pages.join
              S7985.body_pages
              (Pages.join S7986.body_pages S7987.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7988.body_pages
              (Pages.join S7989.body_pages S7990.body_pages))
            (Pages.join
              S7991.body_pages
              (Pages.join S7992.body_pages S7993.body_pages)))
          (Pages.join
            (Pages.join
              S7994.body_pages
              (Pages.join S7995.body_pages S7996.body_pages))
            (Pages.join
              (Pages.join S7997.body_pages S7998.body_pages)
              (Pages.join S7999.body_pages S8000.body_pages)))))))

end Direct300.Proof.G80
