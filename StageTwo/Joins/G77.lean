import Direct300.Schedule

namespace Direct300.S7601

def slice : Slice := ⟨26283817625, 26287119952, 88492833767, 88504477717, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206396 := by decide +kernel

def plan : Schedule 26283817625 26287119952 88492833767 88504477717 :=
  .leaf slice bounds.1

end Direct300.S7601

namespace Direct300.S7602

def slice : Slice := ⟨26287119952, 26290422260, 88504477717, 88516121665, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206395 := by decide +kernel

def plan : Schedule 26287119952 26290422260 88504477717 88516121665 :=
  .leaf slice bounds.1

end Direct300.S7602

namespace Direct300.S7603

def slice : Slice := ⟨26290422260, 26293724550, 88516121665, 88527765615, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206394 := by decide +kernel

def plan : Schedule 26290422260 26293724550 88516121665 88527765615 :=
  .leaf slice bounds.1

end Direct300.S7603

namespace Direct300.S7604

def slice : Slice := ⟨26293724550, 26297026821, 88527765615, 88539409565, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206392 := by decide +kernel

def plan : Schedule 26293724550 26297026821 88527765615 88539409565 :=
  .leaf slice bounds.1

end Direct300.S7604

namespace Direct300.S7605

def slice : Slice := ⟨26297026821, 26300329073, 88539409565, 88551053513, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206391 := by decide +kernel

def plan : Schedule 26297026821 26300329073 88539409565 88551053513 :=
  .leaf slice bounds.1

end Direct300.S7605

namespace Direct300.S7606

def slice : Slice := ⟨26300329073, 26303631307, 88551053513, 88562697465, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206390 := by decide +kernel

def plan : Schedule 26300329073 26303631307 88551053513 88562697465 :=
  .leaf slice bounds.1

end Direct300.S7606

namespace Direct300.S7607

def slice : Slice := ⟨26303631307, 26306933522, 88562697465, 88574341416, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206389 := by decide +kernel

def plan : Schedule 26303631307 26306933522 88562697465 88574341416 :=
  .leaf slice bounds.1

end Direct300.S7607

namespace Direct300.S7608

def slice : Slice := ⟨26306933522, 26310235718, 88574341416, 88585985364, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206388 := by decide +kernel

def plan : Schedule 26306933522 26310235718 88574341416 88585985364 :=
  .leaf slice bounds.1

end Direct300.S7608

namespace Direct300.S7609

def slice : Slice := ⟨26310235718, 26313537895, 88585985364, 88597629313, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206387 := by decide +kernel

def plan : Schedule 26310235718 26313537895 88585985364 88597629313 :=
  .leaf slice bounds.1

end Direct300.S7609

namespace Direct300.S7610

def slice : Slice := ⟨26313537895, 26316840054, 88597629313, 88609273264, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206385 := by decide +kernel

def plan : Schedule 26313537895 26316840054 88597629313 88609273264 :=
  .leaf slice bounds.1

end Direct300.S7610

namespace Direct300.S7611

def slice : Slice := ⟨26316840054, 26320142194, 88609273264, 88620917213, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206384 := by decide +kernel

def plan : Schedule 26316840054 26320142194 88609273264 88620917213 :=
  .leaf slice bounds.1

end Direct300.S7611

namespace Direct300.S7612

def slice : Slice := ⟨26320142194, 26323444315, 88620917213, 88632561161, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206383 := by decide +kernel

def plan : Schedule 26320142194 26323444315 88620917213 88632561161 :=
  .leaf slice bounds.1

end Direct300.S7612

namespace Direct300.S7613

def slice : Slice := ⟨26323444315, 26326746417, 88632561161, 88644205109, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206382 := by decide +kernel

def plan : Schedule 26323444315 26326746417 88632561161 88644205109 :=
  .leaf slice bounds.1

end Direct300.S7613

namespace Direct300.S7614

def slice : Slice := ⟨26326746417, 26330048501, 88644205109, 88655849059, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206381 := by decide +kernel

def plan : Schedule 26326746417 26330048501 88644205109 88655849059 :=
  .leaf slice bounds.1

end Direct300.S7614

namespace Direct300.S7615

def slice : Slice := ⟨26330048501, 26333350566, 88655849059, 88667493007, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206380 := by decide +kernel

def plan : Schedule 26330048501 26333350566 88655849059 88667493007 :=
  .leaf slice bounds.1

end Direct300.S7615

namespace Direct300.S7616

def slice : Slice := ⟨26333350566, 26336652613, 88667493007, 88679136958, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206378 := by decide +kernel

def plan : Schedule 26333350566 26336652613 88667493007 88679136958 :=
  .leaf slice bounds.1

end Direct300.S7616

namespace Direct300.S7617

def slice : Slice := ⟨26336652613, 26339954641, 88679136958, 88690780908, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206377 := by decide +kernel

def plan : Schedule 26336652613 26339954641 88679136958 88690780908 :=
  .leaf slice bounds.1

end Direct300.S7617

namespace Direct300.S7618

def slice : Slice := ⟨26339954641, 26343256650, 88690780908, 88702424857, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206376 := by decide +kernel

def plan : Schedule 26339954641 26343256650 88690780908 88702424857 :=
  .leaf slice bounds.1

end Direct300.S7618

namespace Direct300.S7619

def slice : Slice := ⟨26343256650, 26346558640, 88702424857, 88714068806, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206375 := by decide +kernel

def plan : Schedule 26343256650 26346558640 88702424857 88714068806 :=
  .leaf slice bounds.1

end Direct300.S7619

namespace Direct300.S7620

def slice : Slice := ⟨26346558640, 26349860612, 88714068806, 88725712756, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206374 := by decide +kernel

def plan : Schedule 26346558640 26349860612 88714068806 88725712756 :=
  .leaf slice bounds.1

end Direct300.S7620

namespace Direct300.S7621

def slice : Slice := ⟨26349860612, 26353162565, 88725712756, 88737356704, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206373 := by decide +kernel

def plan : Schedule 26349860612 26353162565 88725712756 88737356704 :=
  .leaf slice bounds.1

end Direct300.S7621

namespace Direct300.S7622

def slice : Slice := ⟨26353162565, 26356464499, 88737356704, 88749000653, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206371 := by decide +kernel

def plan : Schedule 26353162565 26356464499 88737356704 88749000653 :=
  .leaf slice bounds.1

end Direct300.S7622

namespace Direct300.S7623

def slice : Slice := ⟨26356464499, 26359766415, 88749000653, 88760644603, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206370 := by decide +kernel

def plan : Schedule 26356464499 26359766415 88749000653 88760644603 :=
  .leaf slice bounds.1

end Direct300.S7623

namespace Direct300.S7624

def slice : Slice := ⟨26359766415, 26363068312, 88760644603, 88772288552, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206369 := by decide +kernel

def plan : Schedule 26359766415 26363068312 88760644603 88772288552 :=
  .leaf slice bounds.1

end Direct300.S7624

namespace Direct300.S7625

def slice : Slice := ⟨26363068312, 26366370191, 88772288552, 88783932504, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206368 := by decide +kernel

def plan : Schedule 26363068312 26366370191 88772288552 88783932504 :=
  .leaf slice bounds.1

end Direct300.S7625

namespace Direct300.S7626

def slice : Slice := ⟨26366370191, 26369672050, 88783932504, 88795576451, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206367 := by decide +kernel

def plan : Schedule 26366370191 26369672050 88783932504 88795576451 :=
  .leaf slice bounds.1

end Direct300.S7626

namespace Direct300.S7627

def slice : Slice := ⟨26369672050, 26372973892, 88795576451, 88807220402, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206366 := by decide +kernel

def plan : Schedule 26369672050 26372973892 88795576451 88807220402 :=
  .leaf slice bounds.1

end Direct300.S7627

namespace Direct300.S7628

def slice : Slice := ⟨26372973892, 26376275714, 88807220402, 88818864352, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206364 := by decide +kernel

def plan : Schedule 26372973892 26376275714 88807220402 88818864352 :=
  .leaf slice bounds.1

end Direct300.S7628

namespace Direct300.S7629

def slice : Slice := ⟨26376275714, 26379577518, 88818864352, 88830508302, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206363 := by decide +kernel

def plan : Schedule 26376275714 26379577518 88818864352 88830508302 :=
  .leaf slice bounds.1

end Direct300.S7629

namespace Direct300.S7630

def slice : Slice := ⟨26379577518, 26382879303, 88830508302, 88842152250, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206362 := by decide +kernel

def plan : Schedule 26379577518 26382879303 88830508302 88842152250 :=
  .leaf slice bounds.1

end Direct300.S7630

namespace Direct300.S7631

def slice : Slice := ⟨26382879303, 26386181069, 88842152250, 88853796198, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206361 := by decide +kernel

def plan : Schedule 26382879303 26386181069 88842152250 88853796198 :=
  .leaf slice bounds.1

end Direct300.S7631

namespace Direct300.S7632

def slice : Slice := ⟨26386181069, 26389482817, 88853796198, 88865440148, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206360 := by decide +kernel

def plan : Schedule 26386181069 26389482817 88853796198 88865440148 :=
  .leaf slice bounds.1

end Direct300.S7632

namespace Direct300.S7633

def slice : Slice := ⟨26389482817, 26392784546, 88865440148, 88877084097, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206359 := by decide +kernel

def plan : Schedule 26389482817 26392784546 88865440148 88877084097 :=
  .leaf slice bounds.1

end Direct300.S7633

namespace Direct300.S7634

def slice : Slice := ⟨26392784546, 26396086257, 88877084097, 88888728048, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206357 := by decide +kernel

def plan : Schedule 26392784546 26396086257 88877084097 88888728048 :=
  .leaf slice bounds.1

end Direct300.S7634

namespace Direct300.S7635

def slice : Slice := ⟨26396086257, 26399387949, 88888728048, 88900371997, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206356 := by decide +kernel

def plan : Schedule 26396086257 26399387949 88888728048 88900371997 :=
  .leaf slice bounds.1

end Direct300.S7635

namespace Direct300.S7636

def slice : Slice := ⟨26399387949, 26402689622, 88900371997, 88912015946, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206355 := by decide +kernel

def plan : Schedule 26399387949 26402689622 88900371997 88912015946 :=
  .leaf slice bounds.1

end Direct300.S7636

namespace Direct300.S7637

def slice : Slice := ⟨26402689622, 26405991277, 88912015946, 88923659896, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206354 := by decide +kernel

def plan : Schedule 26402689622 26405991277 88912015946 88923659896 :=
  .leaf slice bounds.1

end Direct300.S7637

namespace Direct300.S7638

def slice : Slice := ⟨26405991277, 26409292913, 88923659896, 88935303847, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206353 := by decide +kernel

def plan : Schedule 26405991277 26409292913 88923659896 88935303847 :=
  .leaf slice bounds.1

end Direct300.S7638

namespace Direct300.S7639

def slice : Slice := ⟨26409292913, 26412594530, 88935303847, 88946947794, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206352 := by decide +kernel

def plan : Schedule 26409292913 26412594530 88935303847 88946947794 :=
  .leaf slice bounds.1

end Direct300.S7639

namespace Direct300.S7640

def slice : Slice := ⟨26412594530, 26415896129, 88946947794, 88958591744, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206350 := by decide +kernel

def plan : Schedule 26412594530 26415896129 88946947794 88958591744 :=
  .leaf slice bounds.1

end Direct300.S7640

namespace Direct300.S7641

def slice : Slice := ⟨26415896129, 26419197709, 88958591744, 88970235692, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206349 := by decide +kernel

def plan : Schedule 26415896129 26419197709 88958591744 88970235692 :=
  .leaf slice bounds.1

end Direct300.S7641

namespace Direct300.S7642

def slice : Slice := ⟨26419197709, 26422499271, 88970235692, 88981879644, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206348 := by decide +kernel

def plan : Schedule 26419197709 26422499271 88970235692 88981879644 :=
  .leaf slice bounds.1

end Direct300.S7642

namespace Direct300.S7643

def slice : Slice := ⟨26422499271, 26425800813, 88981879644, 88993523591, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206347 := by decide +kernel

def plan : Schedule 26422499271 26425800813 88981879644 88993523591 :=
  .leaf slice bounds.1

end Direct300.S7643

namespace Direct300.S7644

def slice : Slice := ⟨26425800813, 26429102338, 88993523591, 89005167542, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206346 := by decide +kernel

def plan : Schedule 26425800813 26429102338 88993523591 89005167542 :=
  .leaf slice bounds.1

end Direct300.S7644

namespace Direct300.S7645

def slice : Slice := ⟨26429102338, 26432403843, 89005167542, 89016811489, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206345 := by decide +kernel

def plan : Schedule 26429102338 26432403843 89005167542 89016811489 :=
  .leaf slice bounds.1

end Direct300.S7645

namespace Direct300.S7646

def slice : Slice := ⟨26432403843, 26435705331, 89016811489, 89028455442, 11643953⟩

theorem bounds : slice.Valid ∧ slice.pages = 206343 := by decide +kernel

def plan : Schedule 26432403843 26435705331 89016811489 89028455442 :=
  .leaf slice bounds.1

end Direct300.S7646

namespace Direct300.S7647

def slice : Slice := ⟨26435705331, 26439006799, 89028455442, 89040099389, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206342 := by decide +kernel

def plan : Schedule 26435705331 26439006799 89028455442 89040099389 :=
  .leaf slice bounds.1

end Direct300.S7647

namespace Direct300.S7648

def slice : Slice := ⟨26439006799, 26442308249, 89040099389, 89051743340, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206341 := by decide +kernel

def plan : Schedule 26439006799 26442308249 89040099389 89051743340 :=
  .leaf slice bounds.1

end Direct300.S7648

namespace Direct300.S7649

def slice : Slice := ⟨26442308249, 26445609680, 89051743340, 89063387288, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206340 := by decide +kernel

def plan : Schedule 26442308249 26445609680 89051743340 89063387288 :=
  .leaf slice bounds.1

end Direct300.S7649

namespace Direct300.S7650

def slice : Slice := ⟨26445609680, 26448911093, 89063387288, 89075031238, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206339 := by decide +kernel

def plan : Schedule 26445609680 26448911093 89063387288 89075031238 :=
  .leaf slice bounds.1

end Direct300.S7650

namespace Direct300.S7651

def slice : Slice := ⟨26448911093, 26452212487, 89075031238, 89086675188, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206338 := by decide +kernel

def plan : Schedule 26448911093 26452212487 89075031238 89086675188 :=
  .leaf slice bounds.1

end Direct300.S7651

namespace Direct300.S7652

def slice : Slice := ⟨26452212487, 26455513862, 89086675188, 89098319135, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206336 := by decide +kernel

def plan : Schedule 26452212487 26455513862 89086675188 89098319135 :=
  .leaf slice bounds.1

end Direct300.S7652

namespace Direct300.S7653

def slice : Slice := ⟨26455513862, 26458815219, 89098319135, 89109963086, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206335 := by decide +kernel

def plan : Schedule 26455513862 26458815219 89098319135 89109963086 :=
  .leaf slice bounds.1

end Direct300.S7653

namespace Direct300.S7654

def slice : Slice := ⟨26458815219, 26462116557, 89109963086, 89121607034, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206334 := by decide +kernel

def plan : Schedule 26458815219 26462116557 89109963086 89121607034 :=
  .leaf slice bounds.1

end Direct300.S7654

namespace Direct300.S7655

def slice : Slice := ⟨26462116557, 26465417877, 89121607034, 89133250984, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206333 := by decide +kernel

def plan : Schedule 26462116557 26465417877 89121607034 89133250984 :=
  .leaf slice bounds.1

end Direct300.S7655

namespace Direct300.S7656

def slice : Slice := ⟨26465417877, 26468719178, 89133250984, 89144894933, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206332 := by decide +kernel

def plan : Schedule 26465417877 26468719178 89133250984 89144894933 :=
  .leaf slice bounds.1

end Direct300.S7656

namespace Direct300.S7657

def slice : Slice := ⟨26468719178, 26472020461, 89144894933, 89156538883, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206331 := by decide +kernel

def plan : Schedule 26468719178 26472020461 89144894933 89156538883 :=
  .leaf slice bounds.1

end Direct300.S7657

namespace Direct300.S7658

def slice : Slice := ⟨26472020461, 26475321725, 89156538883, 89168182834, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206329 := by decide +kernel

def plan : Schedule 26472020461 26475321725 89156538883 89168182834 :=
  .leaf slice bounds.1

end Direct300.S7658

namespace Direct300.S7659

def slice : Slice := ⟨26475321725, 26478622970, 89168182834, 89179826781, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206328 := by decide +kernel

def plan : Schedule 26475321725 26478622970 89168182834 89179826781 :=
  .leaf slice bounds.1

end Direct300.S7659

namespace Direct300.S7660

def slice : Slice := ⟨26478622970, 26481924197, 89179826781, 89191470731, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206327 := by decide +kernel

def plan : Schedule 26478622970 26481924197 89179826781 89191470731 :=
  .leaf slice bounds.1

end Direct300.S7660

namespace Direct300.S7661

def slice : Slice := ⟨26481924197, 26485225405, 89191470731, 89203114680, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206326 := by decide +kernel

def plan : Schedule 26481924197 26485225405 89191470731 89203114680 :=
  .leaf slice bounds.1

end Direct300.S7661

namespace Direct300.S7662

def slice : Slice := ⟨26485225405, 26488526595, 89203114680, 89214758630, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206325 := by decide +kernel

def plan : Schedule 26485225405 26488526595 89203114680 89214758630 :=
  .leaf slice bounds.1

end Direct300.S7662

namespace Direct300.S7663

def slice : Slice := ⟨26488526595, 26491827766, 89214758630, 89226402580, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206324 := by decide +kernel

def plan : Schedule 26488526595 26491827766 89214758630 89226402580 :=
  .leaf slice bounds.1

end Direct300.S7663

namespace Direct300.S7664

def slice : Slice := ⟨26491827766, 26495128919, 89226402580, 89238046530, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206323 := by decide +kernel

def plan : Schedule 26491827766 26495128919 89226402580 89238046530 :=
  .leaf slice bounds.1

end Direct300.S7664

namespace Direct300.S7665

def slice : Slice := ⟨26495128919, 26498430053, 89238046530, 89249690480, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206321 := by decide +kernel

def plan : Schedule 26495128919 26498430053 89238046530 89249690480 :=
  .leaf slice bounds.1

end Direct300.S7665

namespace Direct300.S7666

def slice : Slice := ⟨26498430053, 26501731168, 89249690480, 89261334428, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206320 := by decide +kernel

def plan : Schedule 26498430053 26501731168 89249690480 89261334428 :=
  .leaf slice bounds.1

end Direct300.S7666

namespace Direct300.S7667

def slice : Slice := ⟨26501731168, 26505032265, 89261334428, 89272978378, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206319 := by decide +kernel

def plan : Schedule 26501731168 26505032265 89261334428 89272978378 :=
  .leaf slice bounds.1

end Direct300.S7667

namespace Direct300.S7668

def slice : Slice := ⟨26505032265, 26508333343, 89272978378, 89284622326, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206318 := by decide +kernel

def plan : Schedule 26505032265 26508333343 89272978378 89284622326 :=
  .leaf slice bounds.1

end Direct300.S7668

namespace Direct300.S7669

def slice : Slice := ⟨26508333343, 26511634403, 89284622326, 89296266276, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206317 := by decide +kernel

def plan : Schedule 26508333343 26511634403 89284622326 89296266276 :=
  .leaf slice bounds.1

end Direct300.S7669

namespace Direct300.S7670

def slice : Slice := ⟨26511634403, 26514935444, 89296266276, 89307910224, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206316 := by decide +kernel

def plan : Schedule 26511634403 26514935444 89296266276 89307910224 :=
  .leaf slice bounds.1

end Direct300.S7670

namespace Direct300.S7671

def slice : Slice := ⟨26514935444, 26518236467, 89307910224, 89319554174, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206314 := by decide +kernel

def plan : Schedule 26514935444 26518236467 89307910224 89319554174 :=
  .leaf slice bounds.1

end Direct300.S7671

namespace Direct300.S7672

def slice : Slice := ⟨26518236467, 26521537471, 89319554174, 89331198123, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206313 := by decide +kernel

def plan : Schedule 26518236467 26521537471 89319554174 89331198123 :=
  .leaf slice bounds.1

end Direct300.S7672

namespace Direct300.S7673

def slice : Slice := ⟨26521537471, 26524838457, 89331198123, 89342842074, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206312 := by decide +kernel

def plan : Schedule 26521537471 26524838457 89331198123 89342842074 :=
  .leaf slice bounds.1

end Direct300.S7673

namespace Direct300.S7674

def slice : Slice := ⟨26524838457, 26528139424, 89342842074, 89354486023, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206311 := by decide +kernel

def plan : Schedule 26524838457 26528139424 89342842074 89354486023 :=
  .leaf slice bounds.1

end Direct300.S7674

namespace Direct300.S7675

def slice : Slice := ⟨26528139424, 26531440373, 89354486023, 89366129974, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206310 := by decide +kernel

def plan : Schedule 26528139424 26531440373 89354486023 89366129974 :=
  .leaf slice bounds.1

end Direct300.S7675

namespace Direct300.S7676

def slice : Slice := ⟨26531440373, 26534741303, 89366129974, 89377773923, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206309 := by decide +kernel

def plan : Schedule 26531440373 26534741303 89366129974 89377773923 :=
  .leaf slice bounds.1

end Direct300.S7676

namespace Direct300.S7677

def slice : Slice := ⟨26534741303, 26538042214, 89377773923, 89389417871, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206307 := by decide +kernel

def plan : Schedule 26534741303 26538042214 89377773923 89389417871 :=
  .leaf slice bounds.1

end Direct300.S7677

namespace Direct300.S7678

def slice : Slice := ⟨26538042214, 26541343107, 89389417871, 89401061821, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206306 := by decide +kernel

def plan : Schedule 26538042214 26541343107 89389417871 89401061821 :=
  .leaf slice bounds.1

end Direct300.S7678

namespace Direct300.S7679

def slice : Slice := ⟨26541343107, 26544643982, 89401061821, 89412705772, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206305 := by decide +kernel

def plan : Schedule 26541343107 26544643982 89401061821 89412705772 :=
  .leaf slice bounds.1

end Direct300.S7679

namespace Direct300.S7680

def slice : Slice := ⟨26544643982, 26547944838, 89412705772, 89424349721, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206304 := by decide +kernel

def plan : Schedule 26544643982 26547944838 89412705772 89424349721 :=
  .leaf slice bounds.1

end Direct300.S7680

namespace Direct300.S7681

def slice : Slice := ⟨26547944838, 26551245675, 89424349721, 89435993669, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206303 := by decide +kernel

def plan : Schedule 26547944838 26551245675 89424349721 89435993669 :=
  .leaf slice bounds.1

end Direct300.S7681

namespace Direct300.S7682

def slice : Slice := ⟨26551245675, 26554546494, 89435993669, 89447637619, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206302 := by decide +kernel

def plan : Schedule 26551245675 26554546494 89435993669 89447637619 :=
  .leaf slice bounds.1

end Direct300.S7682

namespace Direct300.S7683

def slice : Slice := ⟨26554546494, 26557847294, 89447637619, 89459281567, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206300 := by decide +kernel

def plan : Schedule 26554546494 26557847294 89447637619 89459281567 :=
  .leaf slice bounds.1

end Direct300.S7683

namespace Direct300.S7684

def slice : Slice := ⟨26557847294, 26561148076, 89459281567, 89470925517, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206299 := by decide +kernel

def plan : Schedule 26557847294 26561148076 89459281567 89470925517 :=
  .leaf slice bounds.1

end Direct300.S7684

namespace Direct300.S7685

def slice : Slice := ⟨26561148076, 26564448840, 89470925517, 89482569468, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206298 := by decide +kernel

def plan : Schedule 26561148076 26564448840 89470925517 89482569468 :=
  .leaf slice bounds.1

end Direct300.S7685

namespace Direct300.S7686

def slice : Slice := ⟨26564448840, 26567749584, 89482569468, 89494213414, 11643946⟩

theorem bounds : slice.Valid ∧ slice.pages = 206297 := by decide +kernel

def plan : Schedule 26564448840 26567749584 89482569468 89494213414 :=
  .leaf slice bounds.1

end Direct300.S7686

namespace Direct300.S7687

def slice : Slice := ⟨26567749584, 26571050311, 89494213414, 89505857365, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206296 := by decide +kernel

def plan : Schedule 26567749584 26571050311 89494213414 89505857365 :=
  .leaf slice bounds.1

end Direct300.S7687

namespace Direct300.S7688

def slice : Slice := ⟨26571050311, 26574351019, 89505857365, 89517501317, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 206295 := by decide +kernel

def plan : Schedule 26571050311 26574351019 89505857365 89517501317 :=
  .leaf slice bounds.1

end Direct300.S7688

namespace Direct300.S7689

def slice : Slice := ⟨26574351019, 26577651708, 89517501317, 89529145264, 11643947⟩

theorem bounds : slice.Valid ∧ slice.pages = 206294 := by decide +kernel

def plan : Schedule 26574351019 26577651708 89517501317 89529145264 :=
  .leaf slice bounds.1

end Direct300.S7689

namespace Direct300.S7690

def slice : Slice := ⟨26577651708, 26580952379, 89529145264, 89540789214, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206292 := by decide +kernel

def plan : Schedule 26577651708 26580952379 89529145264 89540789214 :=
  .leaf slice bounds.1

end Direct300.S7690

namespace Direct300.S7691

def slice : Slice := ⟨26580952379, 26584253031, 89540789214, 89552433162, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206291 := by decide +kernel

def plan : Schedule 26580952379 26584253031 89540789214 89552433162 :=
  .leaf slice bounds.1

end Direct300.S7691

namespace Direct300.S7692

def slice : Slice := ⟨26584253031, 26587553665, 89552433162, 89564077112, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206290 := by decide +kernel

def plan : Schedule 26584253031 26587553665 89552433162 89564077112 :=
  .leaf slice bounds.1

end Direct300.S7692

namespace Direct300.S7693

def slice : Slice := ⟨26587553665, 26590854281, 89564077112, 89575721063, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206289 := by decide +kernel

def plan : Schedule 26587553665 26590854281 89564077112 89575721063 :=
  .leaf slice bounds.1

end Direct300.S7693

namespace Direct300.S7694

def slice : Slice := ⟨26590854281, 26594154878, 89575721063, 89587365012, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206288 := by decide +kernel

def plan : Schedule 26590854281 26594154878 89575721063 89587365012 :=
  .leaf slice bounds.1

end Direct300.S7694

namespace Direct300.S7695

def slice : Slice := ⟨26594154878, 26597455456, 89587365012, 89599008961, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206287 := by decide +kernel

def plan : Schedule 26594154878 26597455456 89587365012 89599008961 :=
  .leaf slice bounds.1

end Direct300.S7695

namespace Direct300.S7696

def slice : Slice := ⟨26597455456, 26600756016, 89599008961, 89610652910, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206285 := by decide +kernel

def plan : Schedule 26597455456 26600756016 89599008961 89610652910 :=
  .leaf slice bounds.1

end Direct300.S7696

namespace Direct300.S7697

def slice : Slice := ⟨26600756016, 26604056558, 89610652910, 89622296861, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 206284 := by decide +kernel

def plan : Schedule 26600756016 26604056558 89610652910 89622296861 :=
  .leaf slice bounds.1

end Direct300.S7697

namespace Direct300.S7698

def slice : Slice := ⟨26604056558, 26607357081, 89622296861, 89633940810, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206283 := by decide +kernel

def plan : Schedule 26604056558 26607357081 89622296861 89633940810 :=
  .leaf slice bounds.1

end Direct300.S7698

namespace Direct300.S7699

def slice : Slice := ⟨26607357081, 26610657585, 89633940810, 89645584758, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206282 := by decide +kernel

def plan : Schedule 26607357081 26610657585 89633940810 89645584758 :=
  .leaf slice bounds.1

end Direct300.S7699

namespace Direct300.S7700

def slice : Slice := ⟨26610657585, 26613958071, 89645584758, 89657228707, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 206281 := by decide +kernel

def plan : Schedule 26610657585 26613958071 89645584758 89657228707 :=
  .leaf slice bounds.1

end Direct300.S7700

namespace Direct300.G77

def b19 : Schedule 26283817625 26613958071 88492833767 89657228707 :=
  (.join
    (.join
      (.join
        (.join
          (.join
            (.join
              S7601.plan
              (.join S7602.plan S7603.plan))
            (.join
              S7604.plan
              (.join S7605.plan S7606.plan)))
          (.join
            (.join
              S7607.plan
              (.join S7608.plan S7609.plan))
            (.join
              S7610.plan
              (.join S7611.plan S7612.plan))))
        (.join
          (.join
            (.join
              S7613.plan
              (.join S7614.plan S7615.plan))
            (.join
              S7616.plan
              (.join S7617.plan S7618.plan)))
          (.join
            (.join
              S7619.plan
              (.join S7620.plan S7621.plan))
            (.join
              (.join S7622.plan S7623.plan)
              (.join S7624.plan S7625.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7626.plan
              (.join S7627.plan S7628.plan))
            (.join
              S7629.plan
              (.join S7630.plan S7631.plan)))
          (.join
            (.join
              S7632.plan
              (.join S7633.plan S7634.plan))
            (.join
              S7635.plan
              (.join S7636.plan S7637.plan))))
        (.join
          (.join
            (.join
              S7638.plan
              (.join S7639.plan S7640.plan))
            (.join
              S7641.plan
              (.join S7642.plan S7643.plan)))
          (.join
            (.join
              S7644.plan
              (.join S7645.plan S7646.plan))
            (.join
              (.join S7647.plan S7648.plan)
              (.join S7649.plan S7650.plan))))))
    (.join
      (.join
        (.join
          (.join
            (.join
              S7651.plan
              (.join S7652.plan S7653.plan))
            (.join
              S7654.plan
              (.join S7655.plan S7656.plan)))
          (.join
            (.join
              S7657.plan
              (.join S7658.plan S7659.plan))
            (.join
              S7660.plan
              (.join S7661.plan S7662.plan))))
        (.join
          (.join
            (.join
              S7663.plan
              (.join S7664.plan S7665.plan))
            (.join
              S7666.plan
              (.join S7667.plan S7668.plan)))
          (.join
            (.join
              S7669.plan
              (.join S7670.plan S7671.plan))
            (.join
              (.join S7672.plan S7673.plan)
              (.join S7674.plan S7675.plan)))))
      (.join
        (.join
          (.join
            (.join
              S7676.plan
              (.join S7677.plan S7678.plan))
            (.join
              S7679.plan
              (.join S7680.plan S7681.plan)))
          (.join
            (.join
              S7682.plan
              (.join S7683.plan S7684.plan))
            (.join
              S7685.plan
              (.join S7686.plan S7687.plan))))
        (.join
          (.join
            (.join
              S7688.plan
              (.join S7689.plan S7690.plan))
            (.join
              S7691.plan
              (.join S7692.plan S7693.plan)))
          (.join
            (.join
              S7694.plan
              (.join S7695.plan S7696.plan))
            (.join
              (.join S7697.plan S7698.plan)
              (.join S7699.plan S7700.plan)))))))

end Direct300.G77
