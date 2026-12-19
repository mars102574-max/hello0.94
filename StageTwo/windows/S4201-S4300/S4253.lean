import Direct300.Schedule

namespace Direct300.S4253

def slice : Slice := ⟨15100531965, 15103919325, 49508766074, 49520411083, 11645009⟩

theorem bounds : slice.Valid ∧ slice.pages = 211710 := by decide +kernel

def plan : Schedule 15100531965 15103919325 49508766074 49520411083 :=
  .leaf slice bounds.1

end Direct300.S4253
