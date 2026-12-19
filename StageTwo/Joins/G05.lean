import windows.«S0401-S0500».S0401
import windows.«S0401-S0500».S0402
import windows.«S0401-S0500».S0403
import windows.«S0401-S0500».S0404
import windows.«S0401-S0500».S0405
import windows.«S0401-S0500».S0406
import windows.«S0401-S0500».S0407
import windows.«S0401-S0500».S0408
import windows.«S0401-S0500».S0409
import windows.«S0401-S0500».S0410
import windows.«S0401-S0500».S0411
import windows.«S0401-S0500».S0412
import windows.«S0401-S0500».S0413
import windows.«S0401-S0500».S0414
import windows.«S0401-S0500».S0415
import windows.«S0401-S0500».S0416
import windows.«S0401-S0500».S0417
import windows.«S0401-S0500».S0418
import windows.«S0401-S0500».S0419
import windows.«S0401-S0500».S0420
import windows.«S0401-S0500».S0421
import windows.«S0401-S0500».S0422
import windows.«S0401-S0500».S0423
import windows.«S0401-S0500».S0424
import windows.«S0401-S0500».S0425
import windows.«S0401-S0500».S0426
import windows.«S0401-S0500».S0427
import windows.«S0401-S0500».S0428
import windows.«S0401-S0500».S0429
import windows.«S0401-S0500».S0430
import windows.«S0401-S0500».S0431
import windows.«S0401-S0500».S0432
import windows.«S0401-S0500».S0433
import windows.«S0401-S0500».S0434
import windows.«S0401-S0500».S0435
import windows.«S0401-S0500».S0436
import windows.«S0401-S0500».S0437
import windows.«S0401-S0500».S0438
import windows.«S0401-S0500».S0439
import windows.«S0401-S0500».S0440
import windows.«S0401-S0500».S0441
import windows.«S0401-S0500».S0442
import windows.«S0401-S0500».S0443
import windows.«S0401-S0500».S0444
import windows.«S0401-S0500».S0445
import windows.«S0401-S0500».S0446
import windows.«S0401-S0500».S0447
import windows.«S0401-S0500».S0448
import windows.«S0401-S0500».S0449
import windows.«S0401-S0500».S0450
import windows.«S0401-S0500».S0451
import windows.«S0401-S0500».S0452
import windows.«S0401-S0500».S0453
import windows.«S0401-S0500».S0454
import windows.«S0401-S0500».S0455
import windows.«S0401-S0500».S0456
import windows.«S0401-S0500».S0457
import windows.«S0401-S0500».S0458
import windows.«S0401-S0500».S0459
import windows.«S0401-S0500».S0460
import windows.«S0401-S0500».S0461
import windows.«S0401-S0500».S0462
import windows.«S0401-S0500».S0463
import windows.«S0401-S0500».S0464
import windows.«S0401-S0500».S0465
import windows.«S0401-S0500».S0466
import windows.«S0401-S0500».S0467
import windows.«S0401-S0500».S0468
import windows.«S0401-S0500».S0469
import windows.«S0401-S0500».S0470
import windows.«S0401-S0500».S0471
import windows.«S0401-S0500».S0472
import windows.«S0401-S0500».S0473
import windows.«S0401-S0500».S0474
import windows.«S0401-S0500».S0475
import windows.«S0401-S0500».S0476
import windows.«S0401-S0500».S0477
import windows.«S0401-S0500».S0478
import windows.«S0401-S0500».S0479
import windows.«S0401-S0500».S0480
import windows.«S0401-S0500».S0481
import windows.«S0401-S0500».S0482
import windows.«S0401-S0500».S0483
import windows.«S0401-S0500».S0484
import windows.«S0401-S0500».S0485
import windows.«S0401-S0500».S0486
import windows.«S0401-S0500».S0487
import windows.«S0401-S0500».S0488
import windows.«S0401-S0500».S0489
import windows.«S0401-S0500».S0490
import windows.«S0401-S0500».S0491
import windows.«S0401-S0500».S0492
import windows.«S0401-S0500».S0493
import windows.«S0401-S0500».S0494
import windows.«S0401-S0500».S0495
import windows.«S0401-S0500».S0496
import windows.«S0401-S0500».S0497
import windows.«S0401-S0500».S0498
import windows.«S0401-S0500».S0499
import windows.«S0401-S0500».S0500

namespace Direct300.G05

def b16 : Schedule 1596214590 1600000000 4662502027 4674162293 :=
  S0401.plan

def b17 : Schedule 1600000000 1971747207 4674162293 5825727286 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S0402.plan
              (.join S0403.plan S0404.plan))
            (.join
              S0405.plan
              (.join S0406.plan S0407.plan)))
          (.join
            (.join
              S0408.plan
              (.join S0409.plan S0410.plan))
            (.join
              S0411.plan
              (.join S0412.plan S0413.plan))))
        (.join
          (.join
            (.join
              S0414.plan
              (.join S0415.plan S0416.plan))
            (.join
              S0417.plan
              (.join S0418.plan S0419.plan)))
          (.join
            (.join
              S0420.plan
              (.join S0421.plan S0422.plan))
            (.join
              S0423.plan
              (.join S0424.plan S0425.plan)))))
      (.join
        (.join
          (.join
            (.join
              S0426.plan
              (.join S0427.plan S0428.plan))
            (.join
              S0429.plan
              (.join S0430.plan S0431.plan)))
          (.join
            (.join
              S0432.plan
              (.join S0433.plan S0434.plan))
            (.join
              S0435.plan
              (.join S0436.plan S0437.plan))))
        (.join
          (.join
            (.join
              S0438.plan
              (.join S0439.plan S0440.plan))
            (.join
              S0441.plan
              (.join S0442.plan S0443.plan)))
          (.join
            (.join
              S0444.plan
              (.join S0445.plan S0446.plan))
            (.join
              (.join S0447.plan S0448.plan)
              (.join S0449.plan S0450.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S0451.plan
              (.join S0452.plan S0453.plan))
            (.join
              S0454.plan
              (.join S0455.plan S0456.plan)))
          (.join
            (.join
              S0457.plan
              (.join S0458.plan S0459.plan))
            (.join
              S0460.plan
              (.join S0461.plan S0462.plan))))
        (.join
          (.join
            (.join
              S0463.plan
              (.join S0464.plan S0465.plan))
            (.join
              S0466.plan
              (.join S0467.plan S0468.plan)))
          (.join
            (.join
              S0469.plan
              (.join S0470.plan S0471.plan))
            (.join
              (.join S0472.plan S0473.plan)
              (.join S0474.plan S0475.plan)))))
      (.join
        (.join
          (.join
            (.join
              S0476.plan
              (.join S0477.plan S0478.plan))
            (.join
              S0479.plan
              (.join S0480.plan S0481.plan)))
          (.join
            (.join
              S0482.plan
              (.join S0483.plan S0484.plan))
            (.join
              S0485.plan
              (.join S0486.plan S0487.plan))))
        (.join
          (.join
            (.join
              S0488.plan
              (.join S0489.plan S0490.plan))
            (.join
              S0491.plan
              (.join S0492.plan S0493.plan)))
          (.join
            (.join
              S0494.plan
              (.join S0495.plan S0496.plan))
            (.join
              (.join S0497.plan S0498.plan)
              (.join S0499.plan S0500.plan)))))))

end Direct300.G05
