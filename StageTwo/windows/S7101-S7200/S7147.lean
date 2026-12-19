import Direct300.Schedule

namespace Direct300.S7147

def slice : Slice := ⟨24782583773, 24785894889, 83206480737, 83218124685, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 206945 := by decide +kernel

def plan : Schedule 24782583773 24785894889 83206480737 83218124685 :=
  .leaf slice bounds.1

end Direct300.S7147
