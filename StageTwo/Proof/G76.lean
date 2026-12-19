import windows.«S7501-S7600».S7501
import windows.«S7501-S7600».S7502
import windows.«S7501-S7600».S7503
import windows.«S7501-S7600».S7504
import windows.«S7501-S7600».S7505
import windows.«S7501-S7600».S7506
import windows.«S7501-S7600».S7507
import windows.«S7501-S7600».S7508
import windows.«S7501-S7600».S7509
import windows.«S7501-S7600».S7510
import windows.«S7501-S7600».S7511
import windows.«S7501-S7600».S7512
import windows.«S7501-S7600».S7513
import windows.«S7501-S7600».S7514
import windows.«S7501-S7600».S7515
import windows.«S7501-S7600».S7516
import windows.«S7501-S7600».S7517
import windows.«S7501-S7600».S7518
import windows.«S7501-S7600».S7519
import windows.«S7501-S7600».S7520
import windows.«S7501-S7600».S7521
import windows.«S7501-S7600».S7522
import windows.«S7501-S7600».S7523
import windows.«S7501-S7600».S7524
import windows.«S7501-S7600».S7525
import windows.«S7501-S7600».S7526
import windows.«S7501-S7600».S7527
import windows.«S7501-S7600».S7528
import windows.«S7501-S7600».S7529
import windows.«S7501-S7600».S7530
import windows.«S7501-S7600».S7531
import windows.«S7501-S7600».S7532
import windows.«S7501-S7600».S7533
import windows.«S7501-S7600».S7534
import windows.«S7501-S7600».S7535
import windows.«S7501-S7600».S7536
import windows.«S7501-S7600».S7537
import windows.«S7501-S7600».S7538
import windows.«S7501-S7600».S7539
import windows.«S7501-S7600».S7540
import windows.«S7501-S7600».S7541
import windows.«S7501-S7600».S7542
import windows.«S7501-S7600».S7543
import windows.«S7501-S7600».S7544
import windows.«S7501-S7600».S7545
import windows.«S7501-S7600».S7546
import windows.«S7501-S7600».S7547
import windows.«S7501-S7600».S7548
import windows.«S7501-S7600».S7549
import windows.«S7501-S7600».S7550
import windows.«S7501-S7600».S7551
import windows.«S7501-S7600».S7552
import windows.«S7501-S7600».S7553
import windows.«S7501-S7600».S7554
import windows.«S7501-S7600».S7555
import windows.«S7501-S7600».S7556
import windows.«S7501-S7600».S7557
import windows.«S7501-S7600».S7558
import windows.«S7501-S7600».S7559
import windows.«S7501-S7600».S7560
import windows.«S7501-S7600».S7561
import windows.«S7501-S7600».S7562
import windows.«S7501-S7600».S7563
import windows.«S7501-S7600».S7564
import windows.«S7501-S7600».S7565
import windows.«S7501-S7600».S7566
import windows.«S7501-S7600».S7567
import windows.«S7501-S7600».S7568
import windows.«S7501-S7600».S7569
import windows.«S7501-S7600».S7570
import windows.«S7501-S7600».S7571
import windows.«S7501-S7600».S7572
import windows.«S7501-S7600».S7573
import windows.«S7501-S7600».S7574
import windows.«S7501-S7600».S7575
import windows.«S7501-S7600».S7576
import windows.«S7501-S7600».S7577
import windows.«S7501-S7600».S7578
import windows.«S7501-S7600».S7579
import windows.«S7501-S7600».S7580
import windows.«S7501-S7600».S7581
import windows.«S7501-S7600».S7582
import windows.«S7501-S7600».S7583
import windows.«S7501-S7600».S7584
import windows.«S7501-S7600».S7585
import windows.«S7501-S7600».S7586
import windows.«S7501-S7600».S7587
import windows.«S7501-S7600».S7588
import windows.«S7501-S7600».S7589
import windows.«S7501-S7600».S7590
import windows.«S7501-S7600».S7591
import windows.«S7501-S7600».S7592
import windows.«S7501-S7600».S7593
import windows.«S7501-S7600».S7594
import windows.«S7501-S7600».S7595
import windows.«S7501-S7600».S7596
import windows.«S7501-S7600».S7597
import windows.«S7501-S7600».S7598
import windows.«S7501-S7600».S7599
import windows.«S7501-S7600».S7600

namespace Direct300.Proof.G76
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G76.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7501.solved
              (Solved.join S7502.solved S7503.solved))
            (Solved.join
              S7504.solved
              (Solved.join S7505.solved S7506.solved)))
          (Solved.join
            (Solved.join
              S7507.solved
              (Solved.join S7508.solved S7509.solved))
            (Solved.join
              S7510.solved
              (Solved.join S7511.solved S7512.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7513.solved
              (Solved.join S7514.solved S7515.solved))
            (Solved.join
              S7516.solved
              (Solved.join S7517.solved S7518.solved)))
          (Solved.join
            (Solved.join
              S7519.solved
              (Solved.join S7520.solved S7521.solved))
            (Solved.join
              (Solved.join S7522.solved S7523.solved)
              (Solved.join S7524.solved S7525.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7526.solved
              (Solved.join S7527.solved S7528.solved))
            (Solved.join
              S7529.solved
              (Solved.join S7530.solved S7531.solved)))
          (Solved.join
            (Solved.join
              S7532.solved
              (Solved.join S7533.solved S7534.solved))
            (Solved.join
              S7535.solved
              (Solved.join S7536.solved S7537.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7538.solved
              (Solved.join S7539.solved S7540.solved))
            (Solved.join
              S7541.solved
              (Solved.join S7542.solved S7543.solved)))
          (Solved.join
            (Solved.join
              S7544.solved
              (Solved.join S7545.solved S7546.solved))
            (Solved.join
              (Solved.join S7547.solved S7548.solved)
              (Solved.join S7549.solved S7550.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7551.solved
              (Solved.join S7552.solved S7553.solved))
            (Solved.join
              S7554.solved
              (Solved.join S7555.solved S7556.solved)))
          (Solved.join
            (Solved.join
              S7557.solved
              (Solved.join S7558.solved S7559.solved))
            (Solved.join
              S7560.solved
              (Solved.join S7561.solved S7562.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7563.solved
              (Solved.join S7564.solved S7565.solved))
            (Solved.join
              S7566.solved
              (Solved.join S7567.solved S7568.solved)))
          (Solved.join
            (Solved.join
              S7569.solved
              (Solved.join S7570.solved S7571.solved))
            (Solved.join
              (Solved.join S7572.solved S7573.solved)
              (Solved.join S7574.solved S7575.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7576.solved
              (Solved.join S7577.solved S7578.solved))
            (Solved.join
              S7579.solved
              (Solved.join S7580.solved S7581.solved)))
          (Solved.join
            (Solved.join
              S7582.solved
              (Solved.join S7583.solved S7584.solved))
            (Solved.join
              S7585.solved
              (Solved.join S7586.solved S7587.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7588.solved
              (Solved.join S7589.solved S7590.solved))
            (Solved.join
              S7591.solved
              (Solved.join S7592.solved S7593.solved)))
          (Solved.join
            (Solved.join
              S7594.solved
              (Solved.join S7595.solved S7596.solved))
            (Solved.join
              (Solved.join S7597.solved S7598.solved)
              (Solved.join S7599.solved S7600.solved)))))))

end Direct300.Proof.G76
