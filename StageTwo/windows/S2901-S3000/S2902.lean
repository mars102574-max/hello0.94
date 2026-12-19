import Direct300.Schedule

namespace Direct300.S2902

def slice : Slice := ⟨10487619999, 10491065498, 33776358338, 33788003347, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 215344 := by decide +kernel

def plan : Schedule 10487619999 10491065498 33776358338 33788003347 :=
  .leaf slice bounds.1

end Direct300.S2902
