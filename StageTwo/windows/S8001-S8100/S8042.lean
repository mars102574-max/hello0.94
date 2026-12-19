import Direct300.Schedule

namespace Direct300.S8042

def slice : Slice := ⟨27738363936, 27741658254, 93627815455, 93639459404, 11643949⟩

theorem bounds : slice.Valid ∧ slice.pages = 205895 := by decide +kernel

def plan : Schedule 27738363936 27741658254 93627815455 93639459404 :=
  .leaf slice bounds.1

end Direct300.S8042
