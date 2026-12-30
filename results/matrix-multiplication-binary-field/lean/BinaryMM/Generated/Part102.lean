import BinaryMM.Check
set_option Elab.async false
namespace BinaryMM.Check
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

theorem piece7344 : Covered ⟨222000000, 276500000, 708250000, 805500000, 481000000, 610500000⟩ :=
  .verified 2 (by decide +kernel)

theorem piece7345 : Covered ⟨222000000, 276500000, 611000000, 805500000, 610500000, 740000000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece7346 : Covered ⟨276500000, 331000000, 611000000, 805500000, 481000000, 740000000⟩ :=
  .verified 7 (by decide +kernel)

theorem piece7347 : Covered ⟨222000000, 331000000, 805500000, 1000000000, 481000000, 740000000⟩ :=
  .verified 1 (by decide +kernel)

theorem piece7348 : Covered ⟨331000000, 440000000, 611000000, 1000000000, 222000000, 740000000⟩ :=
  .verified 9 (by decide +kernel)

end BinaryMM.Check
