import windows.«S0901-S1000».S0901
import windows.«S0901-S1000».S0902
import windows.«S0901-S1000».S0903
import windows.«S0901-S1000».S0904
import windows.«S0901-S1000».S0905
import windows.«S0901-S1000».S0906
import windows.«S0901-S1000».S0907
import windows.«S0901-S1000».S0908
import windows.«S0901-S1000».S0909
import windows.«S0901-S1000».S0910
import windows.«S0901-S1000».S0911
import windows.«S0901-S1000».S0912
import windows.«S0901-S1000».S0913
import windows.«S0901-S1000».S0914
import windows.«S0901-S1000».S0915
import windows.«S0901-S1000».S0916
import windows.«S0901-S1000».S0917
import windows.«S0901-S1000».S0918
import windows.«S0901-S1000».S0919
import windows.«S0901-S1000».S0920
import windows.«S0901-S1000».S0921
import windows.«S0901-S1000».S0922
import windows.«S0901-S1000».S0923
import windows.«S0901-S1000».S0924
import windows.«S0901-S1000».S0925
import windows.«S0901-S1000».S0926
import windows.«S0901-S1000».S0927
import windows.«S0901-S1000».S0928
import windows.«S0901-S1000».S0929
import windows.«S0901-S1000».S0930
import windows.«S0901-S1000».S0931
import windows.«S0901-S1000».S0932
import windows.«S0901-S1000».S0933
import windows.«S0901-S1000».S0934
import windows.«S0901-S1000».S0935
import windows.«S0901-S1000».S0936
import windows.«S0901-S1000».S0937
import windows.«S0901-S1000».S0938
import windows.«S0901-S1000».S0939
import windows.«S0901-S1000».S0940
import windows.«S0901-S1000».S0941
import windows.«S0901-S1000».S0942
import windows.«S0901-S1000».S0943
import windows.«S0901-S1000».S0944
import windows.«S0901-S1000».S0945
import windows.«S0901-S1000».S0946
import windows.«S0901-S1000».S0947
import windows.«S0901-S1000».S0948
import windows.«S0901-S1000».S0949
import windows.«S0901-S1000».S0950
import windows.«S0901-S1000».S0951
import windows.«S0901-S1000».S0952
import windows.«S0901-S1000».S0953
import windows.«S0901-S1000».S0954
import windows.«S0901-S1000».S0955
import windows.«S0901-S1000».S0956
import windows.«S0901-S1000».S0957
import windows.«S0901-S1000».S0958
import windows.«S0901-S1000».S0959
import windows.«S0901-S1000».S0960
import windows.«S0901-S1000».S0961
import windows.«S0901-S1000».S0962
import windows.«S0901-S1000».S0963
import windows.«S0901-S1000».S0964
import windows.«S0901-S1000».S0965
import windows.«S0901-S1000».S0966
import windows.«S0901-S1000».S0967
import windows.«S0901-S1000».S0968
import windows.«S0901-S1000».S0969
import windows.«S0901-S1000».S0970
import windows.«S0901-S1000».S0971
import windows.«S0901-S1000».S0972
import windows.«S0901-S1000».S0973
import windows.«S0901-S1000».S0974
import windows.«S0901-S1000».S0975
import windows.«S0901-S1000».S0976
import windows.«S0901-S1000».S0977
import windows.«S0901-S1000».S0978
import windows.«S0901-S1000».S0979
import windows.«S0901-S1000».S0980
import windows.«S0901-S1000».S0981
import windows.«S0901-S1000».S0982
import windows.«S0901-S1000».S0983
import windows.«S0901-S1000».S0984
import windows.«S0901-S1000».S0985
import windows.«S0901-S1000».S0986
import windows.«S0901-S1000».S0987
import windows.«S0901-S1000».S0988
import windows.«S0901-S1000».S0989
import windows.«S0901-S1000».S0990
import windows.«S0901-S1000».S0991
import windows.«S0901-S1000».S0992
import windows.«S0901-S1000».S0993
import windows.«S0901-S1000».S0994
import windows.«S0901-S1000».S0995
import windows.«S0901-S1000».S0996
import windows.«S0901-S1000».S0997
import windows.«S0901-S1000».S0998
import windows.«S0901-S1000».S0999
import windows.«S0901-S1000».S1000

namespace Direct300.Proof.G10
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block17 : Solved Direct300.G10.b17 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0901.solved
              (Solved.join S0902.solved S0903.solved))
            (Solved.join
              S0904.solved
              (Solved.join S0905.solved S0906.solved)))
          (Solved.join
            (Solved.join
              S0907.solved
              (Solved.join S0908.solved S0909.solved))
            (Solved.join
              S0910.solved
              (Solved.join S0911.solved S0912.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0913.solved
              (Solved.join S0914.solved S0915.solved))
            (Solved.join
              S0916.solved
              (Solved.join S0917.solved S0918.solved)))
          (Solved.join
            (Solved.join
              S0919.solved
              (Solved.join S0920.solved S0921.solved))
            (Solved.join
              (Solved.join S0922.solved S0923.solved)
              (Solved.join S0924.solved S0925.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0926.solved
              (Solved.join S0927.solved S0928.solved))
            (Solved.join
              S0929.solved
              (Solved.join S0930.solved S0931.solved)))
          (Solved.join
            (Solved.join
              S0932.solved
              (Solved.join S0933.solved S0934.solved))
            (Solved.join
              S0935.solved
              (Solved.join S0936.solved S0937.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0938.solved
              (Solved.join S0939.solved S0940.solved))
            (Solved.join
              S0941.solved
              (Solved.join S0942.solved S0943.solved)))
          (Solved.join
            (Solved.join
              S0944.solved
              (Solved.join S0945.solved S0946.solved))
            (Solved.join
              (Solved.join S0947.solved S0948.solved)
              (Solved.join S0949.solved S0950.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0951.solved
              (Solved.join S0952.solved S0953.solved))
            (Solved.join
              S0954.solved
              (Solved.join S0955.solved S0956.solved)))
          (Solved.join
            (Solved.join
              S0957.solved
              (Solved.join S0958.solved S0959.solved))
            (Solved.join
              S0960.solved
              (Solved.join S0961.solved S0962.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0963.solved
              (Solved.join S0964.solved S0965.solved))
            (Solved.join
              S0966.solved
              (Solved.join S0967.solved S0968.solved)))
          (Solved.join
            (Solved.join
              S0969.solved
              (Solved.join S0970.solved S0971.solved))
            (Solved.join
              (Solved.join S0972.solved S0973.solved)
              (Solved.join S0974.solved S0975.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S0976.solved
              (Solved.join S0977.solved S0978.solved))
            (Solved.join
              S0979.solved
              (Solved.join S0980.solved S0981.solved)))
          (Solved.join
            (Solved.join
              S0982.solved
              (Solved.join S0983.solved S0984.solved))
            (Solved.join
              S0985.solved
              (Solved.join S0986.solved S0987.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S0988.solved
              (Solved.join S0989.solved S0990.solved))
            (Solved.join
              S0991.solved
              (Solved.join S0992.solved S0993.solved)))
          (Solved.join
            (Solved.join
              S0994.solved
              (Solved.join S0995.solved S0996.solved))
            (Solved.join
              (Solved.join S0997.solved S0998.solved)
              (Solved.join S0999.solved S1000.solved)))))))

end Direct300.Proof.G10
