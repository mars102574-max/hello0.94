import Direct300.Schedule

namespace Direct300.S2189

def slice : Slice := ⟨8016019811, 8019509465, 25473466614, 25485111622, 11645008⟩

theorem bounds : slice.Valid ∧ slice.pages = 218104 := by decide +kernel

def plan : Schedule 8016019811 8019509465 25473466614 25485111622 :=
  .leaf slice bounds.1

end Direct300.S2189
