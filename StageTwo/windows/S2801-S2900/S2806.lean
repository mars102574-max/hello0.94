import Direct300.Schedule

namespace Direct300.S2806

def slice : Slice := ⟨10156600898, 10160051608, 32658437430, 32670082440, 11645010⟩

theorem bounds : slice.Valid ∧ slice.pages = 215670 := by decide +kernel

def plan : Schedule 10156600898 10160051608 32658437430 32670082440 :=
  .leaf slice bounds.1

end Direct300.S2806
