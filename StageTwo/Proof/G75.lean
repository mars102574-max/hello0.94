import windows.«S7401-S7500».S7401
import windows.«S7401-S7500».S7402
import windows.«S7401-S7500».S7403
import windows.«S7401-S7500».S7404
import windows.«S7401-S7500».S7405
import windows.«S7401-S7500».S7406
import windows.«S7401-S7500».S7407
import windows.«S7401-S7500».S7408
import windows.«S7401-S7500».S7409
import windows.«S7401-S7500».S7410
import windows.«S7401-S7500».S7411
import windows.«S7401-S7500».S7412
import windows.«S7401-S7500».S7413
import windows.«S7401-S7500».S7414
import windows.«S7401-S7500».S7415
import windows.«S7401-S7500».S7416
import windows.«S7401-S7500».S7417
import windows.«S7401-S7500».S7418
import windows.«S7401-S7500».S7419
import windows.«S7401-S7500».S7420
import windows.«S7401-S7500».S7421
import windows.«S7401-S7500».S7422
import windows.«S7401-S7500».S7423
import windows.«S7401-S7500».S7424
import windows.«S7401-S7500».S7425
import windows.«S7401-S7500».S7426
import windows.«S7401-S7500».S7427
import windows.«S7401-S7500».S7428
import windows.«S7401-S7500».S7429
import windows.«S7401-S7500».S7430
import windows.«S7401-S7500».S7431
import windows.«S7401-S7500».S7432
import windows.«S7401-S7500».S7433
import windows.«S7401-S7500».S7434
import windows.«S7401-S7500».S7435
import windows.«S7401-S7500».S7436
import windows.«S7401-S7500».S7437
import windows.«S7401-S7500».S7438
import windows.«S7401-S7500».S7439
import windows.«S7401-S7500».S7440
import windows.«S7401-S7500».S7441
import windows.«S7401-S7500».S7442
import windows.«S7401-S7500».S7443
import windows.«S7401-S7500».S7444
import windows.«S7401-S7500».S7445
import windows.«S7401-S7500».S7446
import windows.«S7401-S7500».S7447
import windows.«S7401-S7500».S7448
import windows.«S7401-S7500».S7449
import windows.«S7401-S7500».S7450
import windows.«S7401-S7500».S7451
import windows.«S7401-S7500».S7452
import windows.«S7401-S7500».S7453
import windows.«S7401-S7500».S7454
import windows.«S7401-S7500».S7455
import windows.«S7401-S7500».S7456
import windows.«S7401-S7500».S7457
import windows.«S7401-S7500».S7458
import windows.«S7401-S7500».S7459
import windows.«S7401-S7500».S7460
import windows.«S7401-S7500».S7461
import windows.«S7401-S7500».S7462
import windows.«S7401-S7500».S7463
import windows.«S7401-S7500».S7464
import windows.«S7401-S7500».S7465
import windows.«S7401-S7500».S7466
import windows.«S7401-S7500».S7467
import windows.«S7401-S7500».S7468
import windows.«S7401-S7500».S7469
import windows.«S7401-S7500».S7470
import windows.«S7401-S7500».S7471
import windows.«S7401-S7500».S7472
import windows.«S7401-S7500».S7473
import windows.«S7401-S7500».S7474
import windows.«S7401-S7500».S7475
import windows.«S7401-S7500».S7476
import windows.«S7401-S7500».S7477
import windows.«S7401-S7500».S7478
import windows.«S7401-S7500».S7479
import windows.«S7401-S7500».S7480
import windows.«S7401-S7500».S7481
import windows.«S7401-S7500».S7482
import windows.«S7401-S7500».S7483
import windows.«S7401-S7500».S7484
import windows.«S7401-S7500».S7485
import windows.«S7401-S7500».S7486
import windows.«S7401-S7500».S7487
import windows.«S7401-S7500».S7488
import windows.«S7401-S7500».S7489
import windows.«S7401-S7500».S7490
import windows.«S7401-S7500».S7491
import windows.«S7401-S7500».S7492
import windows.«S7401-S7500».S7493
import windows.«S7401-S7500».S7494
import windows.«S7401-S7500».S7495
import windows.«S7401-S7500».S7496
import windows.«S7401-S7500».S7497
import windows.«S7401-S7500».S7498
import windows.«S7401-S7500».S7499
import windows.«S7401-S7500».S7500

namespace Direct300.Proof.G75
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G75.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7401.solved
              (Solved.join S7402.solved S7403.solved))
            (Solved.join
              S7404.solved
              (Solved.join S7405.solved S7406.solved)))
          (Solved.join
            (Solved.join
              S7407.solved
              (Solved.join S7408.solved S7409.solved))
            (Solved.join
              S7410.solved
              (Solved.join S7411.solved S7412.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7413.solved
              (Solved.join S7414.solved S7415.solved))
            (Solved.join
              S7416.solved
              (Solved.join S7417.solved S7418.solved)))
          (Solved.join
            (Solved.join
              S7419.solved
              (Solved.join S7420.solved S7421.solved))
            (Solved.join
              (Solved.join S7422.solved S7423.solved)
              (Solved.join S7424.solved S7425.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7426.solved
              (Solved.join S7427.solved S7428.solved))
            (Solved.join
              S7429.solved
              (Solved.join S7430.solved S7431.solved)))
          (Solved.join
            (Solved.join
              S7432.solved
              (Solved.join S7433.solved S7434.solved))
            (Solved.join
              S7435.solved
              (Solved.join S7436.solved S7437.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7438.solved
              (Solved.join S7439.solved S7440.solved))
            (Solved.join
              S7441.solved
              (Solved.join S7442.solved S7443.solved)))
          (Solved.join
            (Solved.join
              S7444.solved
              (Solved.join S7445.solved S7446.solved))
            (Solved.join
              (Solved.join S7447.solved S7448.solved)
              (Solved.join S7449.solved S7450.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7451.solved
              (Solved.join S7452.solved S7453.solved))
            (Solved.join
              S7454.solved
              (Solved.join S7455.solved S7456.solved)))
          (Solved.join
            (Solved.join
              S7457.solved
              (Solved.join S7458.solved S7459.solved))
            (Solved.join
              S7460.solved
              (Solved.join S7461.solved S7462.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7463.solved
              (Solved.join S7464.solved S7465.solved))
            (Solved.join
              S7466.solved
              (Solved.join S7467.solved S7468.solved)))
          (Solved.join
            (Solved.join
              S7469.solved
              (Solved.join S7470.solved S7471.solved))
            (Solved.join
              (Solved.join S7472.solved S7473.solved)
              (Solved.join S7474.solved S7475.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S7476.solved
              (Solved.join S7477.solved S7478.solved))
            (Solved.join
              S7479.solved
              (Solved.join S7480.solved S7481.solved)))
          (Solved.join
            (Solved.join
              S7482.solved
              (Solved.join S7483.solved S7484.solved))
            (Solved.join
              S7485.solved
              (Solved.join S7486.solved S7487.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S7488.solved
              (Solved.join S7489.solved S7490.solved))
            (Solved.join
              S7491.solved
              (Solved.join S7492.solved S7493.solved)))
          (Solved.join
            (Solved.join
              S7494.solved
              (Solved.join S7495.solved S7496.solved))
            (Solved.join
              (Solved.join S7497.solved S7498.solved)
              (Solved.join S7499.solved S7500.solved)))))))

def block19_pages : Pages block19.rows :=
  (Pages.join
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7401.body_pages
              (Pages.join S7402.body_pages S7403.body_pages))
            (Pages.join
              S7404.body_pages
              (Pages.join S7405.body_pages S7406.body_pages)))
          (Pages.join
            (Pages.join
              S7407.body_pages
              (Pages.join S7408.body_pages S7409.body_pages))
            (Pages.join
              S7410.body_pages
              (Pages.join S7411.body_pages S7412.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7413.body_pages
              (Pages.join S7414.body_pages S7415.body_pages))
            (Pages.join
              S7416.body_pages
              (Pages.join S7417.body_pages S7418.body_pages)))
          (Pages.join
            (Pages.join
              S7419.body_pages
              (Pages.join S7420.body_pages S7421.body_pages))
            (Pages.join
              (Pages.join S7422.body_pages S7423.body_pages)
              (Pages.join S7424.body_pages S7425.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7426.body_pages
              (Pages.join S7427.body_pages S7428.body_pages))
            (Pages.join
              S7429.body_pages
              (Pages.join S7430.body_pages S7431.body_pages)))
          (Pages.join
            (Pages.join
              S7432.body_pages
              (Pages.join S7433.body_pages S7434.body_pages))
            (Pages.join
              S7435.body_pages
              (Pages.join S7436.body_pages S7437.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7438.body_pages
              (Pages.join S7439.body_pages S7440.body_pages))
            (Pages.join
              S7441.body_pages
              (Pages.join S7442.body_pages S7443.body_pages)))
          (Pages.join
            (Pages.join
              S7444.body_pages
              (Pages.join S7445.body_pages S7446.body_pages))
            (Pages.join
              (Pages.join S7447.body_pages S7448.body_pages)
              (Pages.join S7449.body_pages S7450.body_pages))))))
    (Pages.join
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7451.body_pages
              (Pages.join S7452.body_pages S7453.body_pages))
            (Pages.join
              S7454.body_pages
              (Pages.join S7455.body_pages S7456.body_pages)))
          (Pages.join
            (Pages.join
              S7457.body_pages
              (Pages.join S7458.body_pages S7459.body_pages))
            (Pages.join
              S7460.body_pages
              (Pages.join S7461.body_pages S7462.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7463.body_pages
              (Pages.join S7464.body_pages S7465.body_pages))
            (Pages.join
              S7466.body_pages
              (Pages.join S7467.body_pages S7468.body_pages)))
          (Pages.join
            (Pages.join
              S7469.body_pages
              (Pages.join S7470.body_pages S7471.body_pages))
            (Pages.join
              (Pages.join S7472.body_pages S7473.body_pages)
              (Pages.join S7474.body_pages S7475.body_pages)))))
      (Pages.join
        (Pages.join
          (Pages.join
            (Pages.join
              S7476.body_pages
              (Pages.join S7477.body_pages S7478.body_pages))
            (Pages.join
              S7479.body_pages
              (Pages.join S7480.body_pages S7481.body_pages)))
          (Pages.join
            (Pages.join
              S7482.body_pages
              (Pages.join S7483.body_pages S7484.body_pages))
            (Pages.join
              S7485.body_pages
              (Pages.join S7486.body_pages S7487.body_pages))))
        (Pages.join
          (Pages.join
            (Pages.join
              S7488.body_pages
              (Pages.join S7489.body_pages S7490.body_pages))
            (Pages.join
              S7491.body_pages
              (Pages.join S7492.body_pages S7493.body_pages)))
          (Pages.join
            (Pages.join
              S7494.body_pages
              (Pages.join S7495.body_pages S7496.body_pages))
            (Pages.join
              (Pages.join S7497.body_pages S7498.body_pages)
              (Pages.join S7499.body_pages S7500.body_pages)))))))

end Direct300.Proof.G75
