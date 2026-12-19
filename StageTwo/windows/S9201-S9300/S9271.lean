import Direct300.Schedule

namespace Direct300.S9271

def slice : Slice := ⟨31774468176, 31777742467, 107938229276, 107949873226, 11643950⟩

theorem bounds : slice.Valid ∧ slice.pages = 204644 := by decide +kernel

def plan : Schedule 31774468176 31777742467 107938229276 107949873226 :=
  .leaf slice bounds.1

end Direct300.S9271
