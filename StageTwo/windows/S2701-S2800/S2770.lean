import Direct300.Schedule

namespace Direct300.S2770

def slice : Slice := ⟨10032338357, 10035791071, 32239217090, 32250862101, 11645011⟩

theorem bounds : slice.Valid ∧ slice.pages = 215795 := by decide +kernel

def plan : Schedule 10032338357 10035791071 32239217090 32250862101 :=
  .leaf slice bounds.1

end Direct300.S2770
