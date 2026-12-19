import Direct300.Schedule

namespace Direct300.S7629

def slice : Slice := ⟨26376275714, 26379577518, 88818864352, 88830508302, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 206363 := by decide +kernel

def plan : Schedule 26376275714 26379577518 88818864352 88830508302 :=
  .leaf slice bounds.1

end Direct300.S7629
