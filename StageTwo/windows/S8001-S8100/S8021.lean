import Direct300.Schedule

namespace Direct300.S8021

def slice : Slice := ⟨27669179179, 27672473868, 93383292518, 93394936469, 11643951⟩

theorem bounds : slice.Valid ∧ slice.pages = 205919 := by decide +kernel

def plan : Schedule 27669179179 27672473868 93383292518 93394936469 :=
  .leaf slice bounds.1

end Direct300.S8021
