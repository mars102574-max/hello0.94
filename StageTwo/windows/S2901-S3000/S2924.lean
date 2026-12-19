import Direct300.Schedule

namespace Direct300.S2924

def slice : Slice := ⟨10563408700, 10566853032, 34032548542, 34044193554, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215271 := by decide +kernel

def plan : Schedule 10563408700 10566853032 34032548542 34044193554 :=
  .leaf slice bounds.1

end Direct300.S2924
