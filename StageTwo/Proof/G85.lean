import windows.«S8401-S8500».S8401
import windows.«S8401-S8500».S8402
import windows.«S8401-S8500».S8403
import windows.«S8401-S8500».S8404
import windows.«S8401-S8500».S8405
import windows.«S8401-S8500».S8406
import windows.«S8401-S8500».S8407
import windows.«S8401-S8500».S8408
import windows.«S8401-S8500».S8409
import windows.«S8401-S8500».S8410
import windows.«S8401-S8500».S8411
import windows.«S8401-S8500».S8412
import windows.«S8401-S8500».S8413
import windows.«S8401-S8500».S8414
import windows.«S8401-S8500».S8415
import windows.«S8401-S8500».S8416
import windows.«S8401-S8500».S8417
import windows.«S8401-S8500».S8418
import windows.«S8401-S8500».S8419
import windows.«S8401-S8500».S8420
import windows.«S8401-S8500».S8421
import windows.«S8401-S8500».S8422
import windows.«S8401-S8500».S8423
import windows.«S8401-S8500».S8424
import windows.«S8401-S8500».S8425
import windows.«S8401-S8500».S8426
import windows.«S8401-S8500».S8427
import windows.«S8401-S8500».S8428
import windows.«S8401-S8500».S8429
import windows.«S8401-S8500».S8430
import windows.«S8401-S8500».S8431
import windows.«S8401-S8500».S8432
import windows.«S8401-S8500».S8433
import windows.«S8401-S8500».S8434
import windows.«S8401-S8500».S8435
import windows.«S8401-S8500».S8436
import windows.«S8401-S8500».S8437
import windows.«S8401-S8500».S8438
import windows.«S8401-S8500».S8439
import windows.«S8401-S8500».S8440
import windows.«S8401-S8500».S8441
import windows.«S8401-S8500».S8442
import windows.«S8401-S8500».S8443
import windows.«S8401-S8500».S8444
import windows.«S8401-S8500».S8445
import windows.«S8401-S8500».S8446
import windows.«S8401-S8500».S8447
import windows.«S8401-S8500».S8448
import windows.«S8401-S8500».S8449
import windows.«S8401-S8500».S8450
import windows.«S8401-S8500».S8451
import windows.«S8401-S8500».S8452
import windows.«S8401-S8500».S8453
import windows.«S8401-S8500».S8454
import windows.«S8401-S8500».S8455
import windows.«S8401-S8500».S8456
import windows.«S8401-S8500».S8457
import windows.«S8401-S8500».S8458
import windows.«S8401-S8500».S8459
import windows.«S8401-S8500».S8460
import windows.«S8401-S8500».S8461
import windows.«S8401-S8500».S8462
import windows.«S8401-S8500».S8463
import windows.«S8401-S8500».S8464
import windows.«S8401-S8500».S8465
import windows.«S8401-S8500».S8466
import windows.«S8401-S8500».S8467
import windows.«S8401-S8500».S8468
import windows.«S8401-S8500».S8469
import windows.«S8401-S8500».S8470
import windows.«S8401-S8500».S8471
import windows.«S8401-S8500».S8472
import windows.«S8401-S8500».S8473
import windows.«S8401-S8500».S8474
import windows.«S8401-S8500».S8475
import windows.«S8401-S8500».S8476
import windows.«S8401-S8500».S8477
import windows.«S8401-S8500».S8478
import windows.«S8401-S8500».S8479
import windows.«S8401-S8500».S8480
import windows.«S8401-S8500».S8481
import windows.«S8401-S8500».S8482
import windows.«S8401-S8500».S8483
import windows.«S8401-S8500».S8484
import windows.«S8401-S8500».S8485
import windows.«S8401-S8500».S8486
import windows.«S8401-S8500».S8487
import windows.«S8401-S8500».S8488
import windows.«S8401-S8500».S8489
import windows.«S8401-S8500».S8490
import windows.«S8401-S8500».S8491
import windows.«S8401-S8500».S8492
import windows.«S8401-S8500».S8493
import windows.«S8401-S8500».S8494
import windows.«S8401-S8500».S8495
import windows.«S8401-S8500».S8496
import windows.«S8401-S8500».S8497
import windows.«S8401-S8500».S8498
import windows.«S8401-S8500».S8499
import windows.«S8401-S8500».S8500

namespace Direct300.Proof.G85
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

def block19 : Solved Direct300.G85.b19 :=
  (Solved.join
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8401.solved
              (Solved.join S8402.solved S8403.solved))
            (Solved.join
              S8404.solved
              (Solved.join S8405.solved S8406.solved)))
          (Solved.join
            (Solved.join
              S8407.solved
              (Solved.join S8408.solved S8409.solved))
            (Solved.join
              S8410.solved
              (Solved.join S8411.solved S8412.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8413.solved
              (Solved.join S8414.solved S8415.solved))
            (Solved.join
              S8416.solved
              (Solved.join S8417.solved S8418.solved)))
          (Solved.join
            (Solved.join
              S8419.solved
              (Solved.join S8420.solved S8421.solved))
            (Solved.join
              (Solved.join S8422.solved S8423.solved)
              (Solved.join S8424.solved S8425.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8426.solved
              (Solved.join S8427.solved S8428.solved))
            (Solved.join
              S8429.solved
              (Solved.join S8430.solved S8431.solved)))
          (Solved.join
            (Solved.join
              S8432.solved
              (Solved.join S8433.solved S8434.solved))
            (Solved.join
              S8435.solved
              (Solved.join S8436.solved S8437.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8438.solved
              (Solved.join S8439.solved S8440.solved))
            (Solved.join
              S8441.solved
              (Solved.join S8442.solved S8443.solved)))
          (Solved.join
            (Solved.join
              S8444.solved
              (Solved.join S8445.solved S8446.solved))
            (Solved.join
              (Solved.join S8447.solved S8448.solved)
              (Solved.join S8449.solved S8450.solved))))))
    (Solved.join
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8451.solved
              (Solved.join S8452.solved S8453.solved))
            (Solved.join
              S8454.solved
              (Solved.join S8455.solved S8456.solved)))
          (Solved.join
            (Solved.join
              S8457.solved
              (Solved.join S8458.solved S8459.solved))
            (Solved.join
              S8460.solved
              (Solved.join S8461.solved S8462.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8463.solved
              (Solved.join S8464.solved S8465.solved))
            (Solved.join
              S8466.solved
              (Solved.join S8467.solved S8468.solved)))
          (Solved.join
            (Solved.join
              S8469.solved
              (Solved.join S8470.solved S8471.solved))
            (Solved.join
              (Solved.join S8472.solved S8473.solved)
              (Solved.join S8474.solved S8475.solved)))))
      (Solved.join
        (Solved.join
          (Solved.join
            (Solved.join
              S8476.solved
              (Solved.join S8477.solved S8478.solved))
            (Solved.join
              S8479.solved
              (Solved.join S8480.solved S8481.solved)))
          (Solved.join
            (Solved.join
              S8482.solved
              (Solved.join S8483.solved S8484.solved))
            (Solved.join
              S8485.solved
              (Solved.join S8486.solved S8487.solved))))
        (Solved.join
          (Solved.join
            (Solved.join
              S8488.solved
              (Solved.join S8489.solved S8490.solved))
            (Solved.join
              S8491.solved
              (Solved.join S8492.solved S8493.solved)))
          (Solved.join
            (Solved.join
              S8494.solved
              (Solved.join S8495.solved S8496.solved))
            (Solved.join
              (Solved.join S8497.solved S8498.solved)
              (Solved.join S8499.solved S8500.solved)))))))

end Direct300.Proof.G85
