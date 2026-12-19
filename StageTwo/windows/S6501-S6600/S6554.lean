import Direct300.Schedule

namespace Direct300.S6554

def slice : Slice := ⟨22815455117, 22818778673, 76301618739, 76313262691, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 207723 := by decide +kernel

def plan : Schedule 22815455117 22818778673 76301618739 76313262691 :=
  .leaf slice bounds.1

end Direct300.S6554
