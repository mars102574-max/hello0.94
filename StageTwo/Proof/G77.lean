import windows.«S7601-S7700».S7601
import windows.«S7601-S7700».S7602
import windows.«S7601-S7700».S7603
import windows.«S7601-S7700».S7604
import windows.«S7601-S7700».S7605
import windows.«S7601-S7700».S7606
import windows.«S7601-S7700».S7607
import windows.«S7601-S7700».S7608
import windows.«S7601-S7700».S7609
import windows.«S7601-S7700».S7610
import windows.«S7601-S7700».S7611
import windows.«S7601-S7700».S7612
import windows.«S7601-S7700».S7613
import windows.«S7601-S7700».S7614
import windows.«S7601-S7700».S7615
import windows.«S7601-S7700».S7616
import windows.«S7601-S7700».S7617
import windows.«S7601-S7700».S7618
import windows.«S7601-S7700».S7619
import windows.«S7601-S7700».S7620
import windows.«S7601-S7700».S7621
import windows.«S7601-S7700».S7622
import windows.«S7601-S7700».S7623
import windows.«S7601-S7700».S7624
import windows.«S7601-S7700».S7625
import windows.«S7601-S7700».S7626
import windows.«S7601-S7700».S7627
import windows.«S7601-S7700».S7628
import windows.«S7601-S7700».S7629
import windows.«S7601-S7700».S7630
import windows.«S7601-S7700».S7631
import windows.«S7601-S7700».S7632
import windows.«S7601-S7700».S7633
import windows.«S7601-S7700».S7634
import windows.«S7601-S7700».S7635
import windows.«S7601-S7700».S7636
import windows.«S7601-S7700».S7637
import windows.«S7601-S7700».S7638
import windows.«S7601-S7700».S7639
import windows.«S7601-S7700».S7640
import windows.«S7601-S7700».S7641
import windows.«S7601-S7700».S7642
import windows.«S7601-S7700».S7643
import windows.«S7601-S7700».S7644
import windows.«S7601-S7700».S7645
import windows.«S7601-S7700».S7646
import windows.«S7601-S7700».S7647
import windows.«S7601-S7700».S7648
import windows.«S7601-S7700».S7649
import windows.«S7601-S7700».S7650
import windows.«S7601-S7700».S7651
import windows.«S7601-S7700».S7652
import windows.«S7601-S7700».S7653
import windows.«S7601-S7700».S7654
import windows.«S7601-S7700».S7655
import windows.«S7601-S7700».S7656
import windows.«S7601-S7700».S7657
import windows.«S7601-S7700».S7658
import windows.«S7601-S7700».S7659
import windows.«S7601-S7700».S7660
import windows.«S7601-S7700».S7661
import windows.«S7601-S7700».S7662
import windows.«S7601-S7700».S7663
import windows.«S7601-S7700».S7664
import windows.«S7601-S7700».S7665
import windows.«S7601-S7700».S7666
import windows.«S7601-S7700».S7667
import windows.«S7601-S7700».S7668
import windows.«S7601-S7700».S7669
import windows.«S7601-S7700».S7670
import windows.«S7601-S7700».S7671
import windows.«S7601-S7700».S7672
import windows.«S7601-S7700».S7673
import windows.«S7601-S7700».S7674
import windows.«S7601-S7700».S7675
import windows.«S7601-S7700».S7676
import windows.«S7601-S7700».S7677
import windows.«S7601-S7700».S7678
import windows.«S7601-S7700».S7679
import windows.«S7601-S7700».S7680
import windows.«S7601-S7700».S7681
import windows.«S7601-S7700».S7682
import windows.«S7601-S7700».S7683
import windows.«S7601-S7700».S7684
import windows.«S7601-S7700».S7685
import windows.«S7601-S7700».S7686
import windows.«S7601-S7700».S7687
import windows.«S7601-S7700».S7688
import windows.«S7601-S7700».S7689
import windows.«S7601-S7700».S7690
import windows.«S7601-S7700».S7691
import windows.«S7601-S7700».S7692
import windows.«S7601-S7700».S7693
import windows.«S7601-S7700».S7694
import windows.«S7601-S7700».S7695
import windows.«S7601-S7700».S7696
import windows.«S7601-S7700».S7697
import windows.«S7601-S7700».S7698
import windows.«S7601-S7700».S7699
import windows.«S7601-S7700».S7700

namespace Direct300.Proof.G77
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G77.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7601.solved
              (Solved.join S7602.solved S7603.solved))
            (Solved.join
              S7604.solved
              (Solved.join S7605.solved S7606.solved)))
          (Solved.join
            (Solved.join
              S7607.solved
              (Solved.join S7608.solved S7609.solved))
            (Solved.join
              S7610.solved
              (Solved.join S7611.solved S7612.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7613.solved
              (Solved.join S7614.solved S7615.solved))
            (Solved.join
              S7616.solved
              (Solved.join S7617.solved S7618.solved)))
          (Solved.join
            (Solved.join
              S7619.solved
              (Solved.join S7620.solved S7621.solved))
            (Solved.join
              (Solved.join S7622.solved S7623.solved)
              (Solved.join S7624.solved S7625.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7626.solved
              (Solved.join S7627.solved S7628.solved))
            (Solved.join
              S7629.solved
              (Solved.join S7630.solved S7631.solved)))
          (Solved.join
            (Solved.join
              S7632.solved
              (Solved.join S7633.solved S7634.solved))
            (Solved.join
              S7635.solved
              (Solved.join S7636.solved S7637.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7638.solved
              (Solved.join S7639.solved S7640.solved))
            (Solved.join
              S7641.solved
              (Solved.join S7642.solved S7643.solved)))
          (Solved.join
            (Solved.join
              S7644.solved
              (Solved.join S7645.solved S7646.solved))
            (Solved.join
              (Solved.join S7647.solved S7648.solved)
              (Solved.join S7649.solved S7650.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7651.solved
              (Solved.join S7652.solved S7653.solved))
            (Solved.join
              S7654.solved
              (Solved.join S7655.solved S7656.solved)))
          (Solved.join
            (Solved.join
              S7657.solved
              (Solved.join S7658.solved S7659.solved))
            (Solved.join
              S7660.solved
              (Solved.join S7661.solved S7662.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7663.solved
              (Solved.join S7664.solved S7665.solved))
            (Solved.join
              S7666.solved
              (Solved.join S7667.solved S7668.solved)))
          (Solved.join
            (Solved.join
              S7669.solved
              (Solved.join S7670.solved S7671.solved))
            (Solved.join
              (Solved.join S7672.solved S7673.solved)
              (Solved.join S7674.solved S7675.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7676.solved
              (Solved.join S7677.solved S7678.solved))
            (Solved.join
              S7679.solved
              (Solved.join S7680.solved S7681.solved)))
          (Solved.join
            (Solved.join
              S7682.solved
              (Solved.join S7683.solved S7684.solved))
            (Solved.join
              S7685.solved
              (Solved.join S7686.solved S7687.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7688.solved
              (Solved.join S7689.solved S7690.solved))
            (Solved.join
              S7691.solved
              (Solved.join S7692.solved S7693.solved)))
          (Solved.join
            (Solved.join
              S7694.solved
              (Solved.join S7695.solved S7696.solved))
            (Solved.join
              (Solved.join S7697.solved S7698.solved)
              (Solved.join S7699.solved S7700.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7601.body_pages
              (Pages.join S7602.body_pages S7603.body_pages))
            (Pages.join
              S7604.body_pages
              (Pages.join S7605.body_pages S7606.body_pages)))
          (Pages.join
            (Pages.join
              S7607.body_pages
              (Pages.join S7608.body_pages S7609.body_pages))
            (Pages.join
              S7610.body_pages
              (Pages.join S7611.body_pages S7612.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7613.body_pages
              (Pages.join S7614.body_pages S7615.body_pages))
            (Pages.join
              S7616.body_pages
              (Pages.join S7617.body_pages S7618.body_pages)))
          (Pages.join
            (Pages.join
              S7619.body_pages
              (Pages.join S7620.body_pages S7621.body_pages))
            (Pages.join
              (Pages.join S7622.body_pages S7623.body_pages)
              (Pages.join S7624.body_pages S7625.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7626.body_pages
              (Pages.join S7627.body_pages S7628.body_pages))
            (Pages.join
              S7629.body_pages
              (Pages.join S7630.body_pages S7631.body_pages)))
          (Pages.join
            (Pages.join
              S7632.body_pages
              (Pages.join S7633.body_pages S7634.body_pages))
            (Pages.join
              S7635.body_pages
              (Pages.join S7636.body_pages S7637.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7638.body_pages
              (Pages.join S7639.body_pages S7640.body_pages))
            (Pages.join
              S7641.body_pages
              (Pages.join S7642.body_pages S7643.body_pages)))
          (Pages.join
            (Pages.join
              S7644.body_pages
              (Pages.join S7645.body_pages S7646.body_pages))
            (Pages.join
              (Pages.join S7647.body_pages S7648.body_pages)
              (Pages.join S7649.body_pages S7650.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7651.body_pages
              (Pages.join S7652.body_pages S7653.body_pages))
            (Pages.join
              S7654.body_pages
              (Pages.join S7655.body_pages S7656.body_pages)))
          (Pages.join
            (Pages.join
              S7657.body_pages
              (Pages.join S7658.body_pages S7659.body_pages))
            (Pages.join
              S7660.body_pages
              (Pages.join S7661.body_pages S7662.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7663.body_pages
              (Pages.join S7664.body_pages S7665.body_pages))
            (Pages.join
              S7666.body_pages
              (Pages.join S7667.body_pages S7668.body_pages)))
          (Pages.join
            (Pages.join
              S7669.body_pages
              (Pages.join S7670.body_pages S7671.body_pages))
            (Pages.join
              (Pages.join S7672.body_pages S7673.body_pages)
              (Pages.join S7674.body_pages S7675.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7676.body_pages
              (Pages.join S7677.body_pages S7678.body_pages))
            (Pages.join
              S7679.body_pages
              (Pages.join S7680.body_pages S7681.body_pages)))
          (Pages.join
            (Pages.join
              S7682.body_pages
              (Pages.join S7683.body_pages S7684.body_pages))
            (Pages.join
              S7685.body_pages
              (Pages.join S7686.body_pages S7687.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7688.body_pages
              (Pages.join S7689.body_pages S7690.body_pages))
            (Pages.join
              S7691.body_pages
              (Pages.join S7692.body_pages S7693.body_pages)))
          (Pages.join
            (Pages.join
              S7694.body_pages
              (Pages.join S7695.body_pages S7696.body_pages))
            (Pages.join
              (Pages.join S7697.body_pages S7698.body_pages)
              (Pages.join S7699.body_pages S7700.body_pages)))))))

end Direct300.Proof.G77
