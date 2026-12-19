import windows.«S7801-S7900».S7801
import windows.«S7801-S7900».S7802
import windows.«S7801-S7900».S7803
import windows.«S7801-S7900».S7804
import windows.«S7801-S7900».S7805
import windows.«S7801-S7900».S7806
import windows.«S7801-S7900».S7807
import windows.«S7801-S7900».S7808
import windows.«S7801-S7900».S7809
import windows.«S7801-S7900».S7810
import windows.«S7801-S7900».S7811
import windows.«S7801-S7900».S7812
import windows.«S7801-S7900».S7813
import windows.«S7801-S7900».S7814
import windows.«S7801-S7900».S7815
import windows.«S7801-S7900».S7816
import windows.«S7801-S7900».S7817
import windows.«S7801-S7900».S7818
import windows.«S7801-S7900».S7819
import windows.«S7801-S7900».S7820
import windows.«S7801-S7900».S7821
import windows.«S7801-S7900».S7822
import windows.«S7801-S7900».S7823
import windows.«S7801-S7900».S7824
import windows.«S7801-S7900».S7825
import windows.«S7801-S7900».S7826
import windows.«S7801-S7900».S7827
import windows.«S7801-S7900».S7828
import windows.«S7801-S7900».S7829
import windows.«S7801-S7900».S7830
import windows.«S7801-S7900».S7831
import windows.«S7801-S7900».S7832
import windows.«S7801-S7900».S7833
import windows.«S7801-S7900».S7834
import windows.«S7801-S7900».S7835
import windows.«S7801-S7900».S7836
import windows.«S7801-S7900».S7837
import windows.«S7801-S7900».S7838
import windows.«S7801-S7900».S7839
import windows.«S7801-S7900».S7840
import windows.«S7801-S7900».S7841
import windows.«S7801-S7900».S7842
import windows.«S7801-S7900».S7843
import windows.«S7801-S7900».S7844
import windows.«S7801-S7900».S7845
import windows.«S7801-S7900».S7846
import windows.«S7801-S7900».S7847
import windows.«S7801-S7900».S7848
import windows.«S7801-S7900».S7849
import windows.«S7801-S7900».S7850
import windows.«S7801-S7900».S7851
import windows.«S7801-S7900».S7852
import windows.«S7801-S7900».S7853
import windows.«S7801-S7900».S7854
import windows.«S7801-S7900».S7855
import windows.«S7801-S7900».S7856
import windows.«S7801-S7900».S7857
import windows.«S7801-S7900».S7858
import windows.«S7801-S7900».S7859
import windows.«S7801-S7900».S7860
import windows.«S7801-S7900».S7861
import windows.«S7801-S7900».S7862
import windows.«S7801-S7900».S7863
import windows.«S7801-S7900».S7864
import windows.«S7801-S7900».S7865
import windows.«S7801-S7900».S7866
import windows.«S7801-S7900».S7867
import windows.«S7801-S7900».S7868
import windows.«S7801-S7900».S7869
import windows.«S7801-S7900».S7870
import windows.«S7801-S7900».S7871
import windows.«S7801-S7900».S7872
import windows.«S7801-S7900».S7873
import windows.«S7801-S7900».S7874
import windows.«S7801-S7900».S7875
import windows.«S7801-S7900».S7876
import windows.«S7801-S7900».S7877
import windows.«S7801-S7900».S7878
import windows.«S7801-S7900».S7879
import windows.«S7801-S7900».S7880
import windows.«S7801-S7900».S7881
import windows.«S7801-S7900».S7882
import windows.«S7801-S7900».S7883
import windows.«S7801-S7900».S7884
import windows.«S7801-S7900».S7885
import windows.«S7801-S7900».S7886
import windows.«S7801-S7900».S7887
import windows.«S7801-S7900».S7888
import windows.«S7801-S7900».S7889
import windows.«S7801-S7900».S7890
import windows.«S7801-S7900».S7891
import windows.«S7801-S7900».S7892
import windows.«S7801-S7900».S7893
import windows.«S7801-S7900».S7894
import windows.«S7801-S7900».S7895
import windows.«S7801-S7900».S7896
import windows.«S7801-S7900».S7897
import windows.«S7801-S7900».S7898
import windows.«S7801-S7900».S7899
import windows.«S7801-S7900».S7900

namespace Direct300.Proof.G79
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G79.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7801.solved
              (Solved.join S7802.solved S7803.solved))
            (Solved.join
              S7804.solved
              (Solved.join S7805.solved S7806.solved)))
          (Solved.join
            (Solved.join
              S7807.solved
              (Solved.join S7808.solved S7809.solved))
            (Solved.join
              S7810.solved
              (Solved.join S7811.solved S7812.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7813.solved
              (Solved.join S7814.solved S7815.solved))
            (Solved.join
              S7816.solved
              (Solved.join S7817.solved S7818.solved)))
          (Solved.join
            (Solved.join
              S7819.solved
              (Solved.join S7820.solved S7821.solved))
            (Solved.join
              (Solved.join S7822.solved S7823.solved)
              (Solved.join S7824.solved S7825.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7826.solved
              (Solved.join S7827.solved S7828.solved))
            (Solved.join
              S7829.solved
              (Solved.join S7830.solved S7831.solved)))
          (Solved.join
            (Solved.join
              S7832.solved
              (Solved.join S7833.solved S7834.solved))
            (Solved.join
              S7835.solved
              (Solved.join S7836.solved S7837.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7838.solved
              (Solved.join S7839.solved S7840.solved))
            (Solved.join
              S7841.solved
              (Solved.join S7842.solved S7843.solved)))
          (Solved.join
            (Solved.join
              S7844.solved
              (Solved.join S7845.solved S7846.solved))
            (Solved.join
              (Solved.join S7847.solved S7848.solved)
              (Solved.join S7849.solved S7850.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7851.solved
              (Solved.join S7852.solved S7853.solved))
            (Solved.join
              S7854.solved
              (Solved.join S7855.solved S7856.solved)))
          (Solved.join
            (Solved.join
              S7857.solved
              (Solved.join S7858.solved S7859.solved))
            (Solved.join
              S7860.solved
              (Solved.join S7861.solved S7862.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7863.solved
              (Solved.join S7864.solved S7865.solved))
            (Solved.join
              S7866.solved
              (Solved.join S7867.solved S7868.solved)))
          (Solved.join
            (Solved.join
              S7869.solved
              (Solved.join S7870.solved S7871.solved))
            (Solved.join
              (Solved.join S7872.solved S7873.solved)
              (Solved.join S7874.solved S7875.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7876.solved
              (Solved.join S7877.solved S7878.solved))
            (Solved.join
              S7879.solved
              (Solved.join S7880.solved S7881.solved)))
          (Solved.join
            (Solved.join
              S7882.solved
              (Solved.join S7883.solved S7884.solved))
            (Solved.join
              S7885.solved
              (Solved.join S7886.solved S7887.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7888.solved
              (Solved.join S7889.solved S7890.solved))
            (Solved.join
              S7891.solved
              (Solved.join S7892.solved S7893.solved)))
          (Solved.join
            (Solved.join
              S7894.solved
              (Solved.join S7895.solved S7896.solved))
            (Solved.join
              (Solved.join S7897.solved S7898.solved)
              (Solved.join S7899.solved S7900.solved)))))))

end Direct300.Proof.G79
