import Direct300.Schedule

namespace Direct300.S2231

def slice : Slice := ⟨8162523349, 8166009993, 25962557009, 25974202021, 11645012⟩

theorem bounds : slice.Valid ∧ slice.pages = 217916 := by decide +kernel

def plan : Schedule 8162523349 8166009993 25962557009 25974202021 :=
  .leaf slice bounds.1

end Direct300.S2231
