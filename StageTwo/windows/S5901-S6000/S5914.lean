import Direct300.Schedule

namespace Direct300.S5914

def slice : Slice := ⟨20683700568, 20687038999, 68849491118, 68861135069, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 208652 := by decide +kernel

def plan : Schedule 20683700568 20687038999 68849491118 68861135069 :=
  .leaf slice bounds.1

end Direct300.S5914
