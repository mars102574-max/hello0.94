import windows.«S7701-S7800».S7701
import windows.«S7701-S7800».S7702
import windows.«S7701-S7800».S7703
import windows.«S7701-S7800».S7704
import windows.«S7701-S7800».S7705
import windows.«S7701-S7800».S7706
import windows.«S7701-S7800».S7707
import windows.«S7701-S7800».S7708
import windows.«S7701-S7800».S7709
import windows.«S7701-S7800».S7710
import windows.«S7701-S7800».S7711
import windows.«S7701-S7800».S7712
import windows.«S7701-S7800».S7713
import windows.«S7701-S7800».S7714
import windows.«S7701-S7800».S7715
import windows.«S7701-S7800».S7716
import windows.«S7701-S7800».S7717
import windows.«S7701-S7800».S7718
import windows.«S7701-S7800».S7719
import windows.«S7701-S7800».S7720
import windows.«S7701-S7800».S7721
import windows.«S7701-S7800».S7722
import windows.«S7701-S7800».S7723
import windows.«S7701-S7800».S7724
import windows.«S7701-S7800».S7725
import windows.«S7701-S7800».S7726
import windows.«S7701-S7800».S7727
import windows.«S7701-S7800».S7728
import windows.«S7701-S7800».S7729
import windows.«S7701-S7800».S7730
import windows.«S7701-S7800».S7731
import windows.«S7701-S7800».S7732
import windows.«S7701-S7800».S7733
import windows.«S7701-S7800».S7734
import windows.«S7701-S7800».S7735
import windows.«S7701-S7800».S7736
import windows.«S7701-S7800».S7737
import windows.«S7701-S7800».S7738
import windows.«S7701-S7800».S7739
import windows.«S7701-S7800».S7740
import windows.«S7701-S7800».S7741
import windows.«S7701-S7800».S7742
import windows.«S7701-S7800».S7743
import windows.«S7701-S7800».S7744
import windows.«S7701-S7800».S7745
import windows.«S7701-S7800».S7746
import windows.«S7701-S7800».S7747
import windows.«S7701-S7800».S7748
import windows.«S7701-S7800».S7749
import windows.«S7701-S7800».S7750
import windows.«S7701-S7800».S7751
import windows.«S7701-S7800».S7752
import windows.«S7701-S7800».S7753
import windows.«S7701-S7800».S7754
import windows.«S7701-S7800».S7755
import windows.«S7701-S7800».S7756
import windows.«S7701-S7800».S7757
import windows.«S7701-S7800».S7758
import windows.«S7701-S7800».S7759
import windows.«S7701-S7800».S7760
import windows.«S7701-S7800».S7761
import windows.«S7701-S7800».S7762
import windows.«S7701-S7800».S7763
import windows.«S7701-S7800».S7764
import windows.«S7701-S7800».S7765
import windows.«S7701-S7800».S7766
import windows.«S7701-S7800».S7767
import windows.«S7701-S7800».S7768
import windows.«S7701-S7800».S7769
import windows.«S7701-S7800».S7770
import windows.«S7701-S7800».S7771
import windows.«S7701-S7800».S7772
import windows.«S7701-S7800».S7773
import windows.«S7701-S7800».S7774
import windows.«S7701-S7800».S7775
import windows.«S7701-S7800».S7776
import windows.«S7701-S7800».S7777
import windows.«S7701-S7800».S7778
import windows.«S7701-S7800».S7779
import windows.«S7701-S7800».S7780
import windows.«S7701-S7800».S7781
import windows.«S7701-S7800».S7782
import windows.«S7701-S7800».S7783
import windows.«S7701-S7800».S7784
import windows.«S7701-S7800».S7785
import windows.«S7701-S7800».S7786
import windows.«S7701-S7800».S7787
import windows.«S7701-S7800».S7788
import windows.«S7701-S7800».S7789
import windows.«S7701-S7800».S7790
import windows.«S7701-S7800».S7791
import windows.«S7701-S7800».S7792
import windows.«S7701-S7800».S7793
import windows.«S7701-S7800».S7794
import windows.«S7701-S7800».S7795
import windows.«S7701-S7800».S7796
import windows.«S7701-S7800».S7797
import windows.«S7701-S7800».S7798
import windows.«S7701-S7800».S7799
import windows.«S7701-S7800».S7800

namespace Direct300.Proof.G78
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G78.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7701.solved
              (Solved.join S7702.solved S7703.solved))
            (Solved.join
              S7704.solved
              (Solved.join S7705.solved S7706.solved)))
          (Solved.join
            (Solved.join
              S7707.solved
              (Solved.join S7708.solved S7709.solved))
            (Solved.join
              S7710.solved
              (Solved.join S7711.solved S7712.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7713.solved
              (Solved.join S7714.solved S7715.solved))
            (Solved.join
              S7716.solved
              (Solved.join S7717.solved S7718.solved)))
          (Solved.join
            (Solved.join
              S7719.solved
              (Solved.join S7720.solved S7721.solved))
            (Solved.join
              (Solved.join S7722.solved S7723.solved)
              (Solved.join S7724.solved S7725.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7726.solved
              (Solved.join S7727.solved S7728.solved))
            (Solved.join
              S7729.solved
              (Solved.join S7730.solved S7731.solved)))
          (Solved.join
            (Solved.join
              S7732.solved
              (Solved.join S7733.solved S7734.solved))
            (Solved.join
              S7735.solved
              (Solved.join S7736.solved S7737.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7738.solved
              (Solved.join S7739.solved S7740.solved))
            (Solved.join
              S7741.solved
              (Solved.join S7742.solved S7743.solved)))
          (Solved.join
            (Solved.join
              S7744.solved
              (Solved.join S7745.solved S7746.solved))
            (Solved.join
              (Solved.join S7747.solved S7748.solved)
              (Solved.join S7749.solved S7750.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7751.solved
              (Solved.join S7752.solved S7753.solved))
            (Solved.join
              S7754.solved
              (Solved.join S7755.solved S7756.solved)))
          (Solved.join
            (Solved.join
              S7757.solved
              (Solved.join S7758.solved S7759.solved))
            (Solved.join
              S7760.solved
              (Solved.join S7761.solved S7762.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7763.solved
              (Solved.join S7764.solved S7765.solved))
            (Solved.join
              S7766.solved
              (Solved.join S7767.solved S7768.solved)))
          (Solved.join
            (Solved.join
              S7769.solved
              (Solved.join S7770.solved S7771.solved))
            (Solved.join
              (Solved.join S7772.solved S7773.solved)
              (Solved.join S7774.solved S7775.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7776.solved
              (Solved.join S7777.solved S7778.solved))
            (Solved.join
              S7779.solved
              (Solved.join S7780.solved S7781.solved)))
          (Solved.join
            (Solved.join
              S7782.solved
              (Solved.join S7783.solved S7784.solved))
            (Solved.join
              S7785.solved
              (Solved.join S7786.solved S7787.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7788.solved
              (Solved.join S7789.solved S7790.solved))
            (Solved.join
              S7791.solved
              (Solved.join S7792.solved S7793.solved)))
          (Solved.join
            (Solved.join
              S7794.solved
              (Solved.join S7795.solved S7796.solved))
            (Solved.join
              (Solved.join S7797.solved S7798.solved)
              (Solved.join S7799.solved S7800.solved)))))))

end Direct300.Proof.G78
