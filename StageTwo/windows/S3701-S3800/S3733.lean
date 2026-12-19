import Direct300.Schedule

namespace Direct300.S3733

def slice : Slice := ⟨13334114433, 13337521412, 43453361173, 43465006181, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 212937 := by decide +kernel

def plan : Schedule 13334114433 13337521412 43453361173 43465006181 :=
  .leaf slice bounds.1

end Direct300.S3733
