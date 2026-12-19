import Direct300.Schedule

namespace Direct300.S7962

def slice : Slice := ⟨27474761190, 27478056926, 92696299502, 92707943454, 11643952⟩

theorem bounds : slice.Valid ∧ slice.pages = 205984 := by decide +kernel

def plan : Schedule 27474761190 27478056926 92696299502 92707943454 :=
  .leaf slice bounds.1

end Direct300.S7962
