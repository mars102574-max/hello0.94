import Direct300.Schedule

namespace Direct300.S7963

def slice : Slice := ⟨27478056926, 27481352643, 92707943454, 92719587402, 11643948⟩

theorem bounds : slice.Valid ∧ slice.pages = 205983 := by decide +kernel

def plan : Schedule 27478056926 27481352643 92707943454 92719587402 :=
  .leaf slice bounds.1

end Direct300.S7963
