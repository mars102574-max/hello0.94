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

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7701.body_pages
              (Pages.join S7702.body_pages S7703.body_pages))
            (Pages.join
              S7704.body_pages
              (Pages.join S7705.body_pages S7706.body_pages)))
          (Pages.join
            (Pages.join
              S7707.body_pages
              (Pages.join S7708.body_pages S7709.body_pages))
            (Pages.join
              S7710.body_pages
              (Pages.join S7711.body_pages S7712.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7713.body_pages
              (Pages.join S7714.body_pages S7715.body_pages))
            (Pages.join
              S7716.body_pages
              (Pages.join S7717.body_pages S7718.body_pages)))
          (Pages.join
            (Pages.join
              S7719.body_pages
              (Pages.join S7720.body_pages S7721.body_pages))
            (Pages.join
              (Pages.join S7722.body_pages S7723.body_pages)
              (Pages.join S7724.body_pages S7725.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7726.body_pages
              (Pages.join S7727.body_pages S7728.body_pages))
            (Pages.join
              S7729.body_pages
              (Pages.join S7730.body_pages S7731.body_pages)))
          (Pages.join
            (Pages.join
              S7732.body_pages
              (Pages.join S7733.body_pages S7734.body_pages))
            (Pages.join
              S7735.body_pages
              (Pages.join S7736.body_pages S7737.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7738.body_pages
              (Pages.join S7739.body_pages S7740.body_pages))
            (Pages.join
              S7741.body_pages
              (Pages.join S7742.body_pages S7743.body_pages)))
          (Pages.join
            (Pages.join
              S7744.body_pages
              (Pages.join S7745.body_pages S7746.body_pages))
            (Pages.join
              (Pages.join S7747.body_pages S7748.body_pages)
              (Pages.join S7749.body_pages S7750.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7751.body_pages
              (Pages.join S7752.body_pages S7753.body_pages))
            (Pages.join
              S7754.body_pages
              (Pages.join S7755.body_pages S7756.body_pages)))
          (Pages.join
            (Pages.join
              S7757.body_pages
              (Pages.join S7758.body_pages S7759.body_pages))
            (Pages.join
              S7760.body_pages
              (Pages.join S7761.body_pages S7762.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7763.body_pages
              (Pages.join S7764.body_pages S7765.body_pages))
            (Pages.join
              S7766.body_pages
              (Pages.join S7767.body_pages S7768.body_pages)))
          (Pages.join
            (Pages.join
              S7769.body_pages
              (Pages.join S7770.body_pages S7771.body_pages))
            (Pages.join
              (Pages.join S7772.body_pages S7773.body_pages)
              (Pages.join S7774.body_pages S7775.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7776.body_pages
              (Pages.join S7777.body_pages S7778.body_pages))
            (Pages.join
              S7779.body_pages
              (Pages.join S7780.body_pages S7781.body_pages)))
          (Pages.join
            (Pages.join
              S7782.body_pages
              (Pages.join S7783.body_pages S7784.body_pages))
            (Pages.join
              S7785.body_pages
              (Pages.join S7786.body_pages S7787.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7788.body_pages
              (Pages.join S7789.body_pages S7790.body_pages))
            (Pages.join
              S7791.body_pages
              (Pages.join S7792.body_pages S7793.body_pages)))
          (Pages.join
            (Pages.join
              S7794.body_pages
              (Pages.join S7795.body_pages S7796.body_pages))
            (Pages.join
              (Pages.join S7797.body_pages S7798.body_pages)
              (Pages.join S7799.body_pages S7800.body_pages)))))))

end Direct300.Proof.G78
