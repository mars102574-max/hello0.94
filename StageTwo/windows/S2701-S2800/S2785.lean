import Direct300.Schedule

namespace Direct300.S2785

def slice : Slice := ⟨10084123189, 10087575065, 32413892232, 32425537244, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 215743 := by decide +kernel

def plan : Schedule 10084123189 10087575065 32413892232 32425537244 :=
  .leaf slice bounds.1

end Direct300.S2785
