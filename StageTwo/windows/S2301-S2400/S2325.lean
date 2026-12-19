import Direct300.Schedule

namespace Direct300.S2325

def slice : Slice := ⟨8489962289, 8493442412, 27057187895, 27068832908, 11645013⟩

theorem bounds : slice.Valid ∧ slice.pages = 217508 := by decide +kernel

def plan : Schedule 8489962289 8493442412 27057187895 27068832908 :=
  .leaf slice bounds.1

end Direct300.S2325
